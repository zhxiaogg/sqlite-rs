/-
  Human-owned formal specification of the 100-byte SQLite3 database file header.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/

namespace VSqlite.Specs

/-- Size in bytes of the SQLite3 database header. -/
def sqliteHeaderSize : Nat := 100

/-- Minimum usable page size (`page_size - reserved_space`) per SQLite3 specification. -/
def minUsablePageSize : UInt32 := 480

/-- Magic 16-byte prefix `"SQLite format 3\0"`. -/
def sqliteHeaderMagicBytes : List UInt8 :=
  [83, 81, 76, 105, 116, 101, 32, 102, 111, 114, 109, 97, 116, 32, 51, 0]

/-- Valid SQLite3 page size: power of two in `512..=65536`. -/
def isValidPageSize (ps : UInt32) : Bool :=
  ps == 512 || ps == 1024 || ps == 2048 || ps == 4096 ||
  ps == 8192 || ps == 16384 || ps == 32768 || ps == 65536

/-- Abstract representation of the 100-byte SQLite3 database file header. -/
structure HeaderSpec where
  pageSize : UInt32
  writeVersion : UInt8
  readVersion : UInt8
  reservedSpace : UInt8
  fileChangeCounter : UInt32
  databaseSizePages : UInt32
  firstFreelistTrunkPage : UInt32
  totalFreelistPages : UInt32
  schemaCookie : UInt32
  schemaFormat : UInt32
  defaultPageCacheSize : UInt32
  largestRootBtreePage : UInt32
  textEncoding : UInt32
  userVersion : UInt32
  incrementalVacuumMode : UInt32
  applicationId : UInt32
  versionValidFor : UInt32
  sqliteVersionNumber : UInt32
  deriving DecidableEq, Repr

/-- Validity invariant for a SQLite3 database header (SQLite File Format §1.3).
    - `writeVersion ≥ 1` (`1` = legacy, `2` = WAL, `> 2` = future read-only format per §1.3.3)
    - `readVersion ∈ {1, 2}`
    - `pageSize - reservedSpace ≥ 480`
    - `schemaFormat ≤ 4`
    - `textEncoding ∈ {1, 2, 3}`, or `0` when `schemaFormat == 0` (empty/schema-less database)
    - `largestRootBtreePage == 0 → incrementalVacuumMode == 0` (§1.3.13) -/
def isValidHeaderSpec (h : HeaderSpec) : Bool :=
  isValidPageSize h.pageSize &&
  (h.writeVersion ≥ 1) &&
  (h.readVersion == 1 || h.readVersion == 2) &&
  (h.pageSize - h.reservedSpace.toUInt32 ≥ minUsablePageSize) &&
  (h.schemaFormat ≤ 4) &&
  (h.textEncoding == 1 || h.textEncoding == 2 || h.textEncoding == 3 ||
    (h.textEncoding == 0 && h.schemaFormat == 0)) &&
  (h.largestRootBtreePage != 0 || h.incrementalVacuumMode == 0)

/-- Big-endian 2-byte encoding of a `UInt16`. -/
def u16ToBeBytes (v : UInt16) : List UInt8 :=
  [(v >>> 8).toUInt8, (v &&& 0xff).toUInt8]

/-- Big-endian 4-byte encoding of a `UInt32`. -/
def u32ToBeBytes (v : UInt32) : List UInt8 :=
  [ (v >>> 24).toUInt8
  , ((v >>> 16) &&& 0xff).toUInt8
  , ((v >>> 8) &&& 0xff).toUInt8
  , (v &&& 0xff).toUInt8 ]

/-- Canonical 100-byte SQLite3 database header byte layout for `h`. -/
def specEncodeHeaderBytes (h : HeaderSpec) : List UInt8 :=
  let psRaw : UInt16 := if h.pageSize == 65536 then 1 else h.pageSize.toUInt16
  sqliteHeaderMagicBytes ++
  u16ToBeBytes psRaw ++
  [h.writeVersion, h.readVersion, h.reservedSpace, 64, 32, 32] ++
  u32ToBeBytes h.fileChangeCounter ++
  u32ToBeBytes h.databaseSizePages ++
  u32ToBeBytes h.firstFreelistTrunkPage ++
  u32ToBeBytes h.totalFreelistPages ++
  u32ToBeBytes h.schemaCookie ++
  u32ToBeBytes h.schemaFormat ++
  u32ToBeBytes h.defaultPageCacheSize ++
  u32ToBeBytes h.largestRootBtreePage ++
  u32ToBeBytes h.textEncoding ++
  u32ToBeBytes h.userVersion ++
  u32ToBeBytes h.incrementalVacuumMode ++
  u32ToBeBytes h.applicationId ++
  List.replicate 20 (0 : UInt8) ++
  u32ToBeBytes h.versionValidFor ++
  u32ToBeBytes h.sqliteVersionNumber

/-- Abstract decode error for the 100-byte SQLite3 header. -/
inductive HeaderDecodeError where
  | unexpectedEof
  | invalidHeader
  deriving DecidableEq, Repr

/-- Big-endian `UInt16` read from `bs` at `off` (defaulting to `0` if out of bounds). -/
def readU16BeSpec (bs : List UInt8) (off : Nat) : UInt16 :=
  ((bs.getD off 0).toUInt16 <<< 8) ||| (bs.getD (off + 1) 0).toUInt16

/-- Big-endian `UInt32` read from `bs` at `off` (defaulting to `0` if out of bounds). -/
def readU32BeSpec (bs : List UInt8) (off : Nat) : UInt32 :=
  ((bs.getD off 0).toUInt32 <<< 24) |||
  ((bs.getD (off + 1) 0).toUInt32 <<< 16) |||
  ((bs.getD (off + 2) 0).toUInt32 <<< 8) |||
  (bs.getD (off + 3) 0).toUInt32

/-- Abstract specification of decoding a 100-byte SQLite3 database header from `bs`. -/
def specDecodeHeader (bs : List UInt8) : Except HeaderDecodeError HeaderSpec :=
  if bs.length < sqliteHeaderSize then
    .error .unexpectedEof
  else if bs.take 16 != sqliteHeaderMagicBytes then
    .error .invalidHeader
  else if bs.getD 21 0 != 64 || bs.getD 22 0 != 32 || bs.getD 23 0 != 32 then
    .error .invalidHeader
  else if (bs.drop 72).take 20 != List.replicate 20 (0 : UInt8) then
    .error .invalidHeader
  else
    let psRaw := readU16BeSpec bs 16
    let ps : UInt32 := if psRaw == 1 then 65536 else psRaw.toUInt32
    let h : HeaderSpec :=
      { pageSize := ps
      , writeVersion := bs.getD 18 0
      , readVersion := bs.getD 19 0
      , reservedSpace := bs.getD 20 0
      , fileChangeCounter := readU32BeSpec bs 24
      , databaseSizePages := readU32BeSpec bs 28
      , firstFreelistTrunkPage := readU32BeSpec bs 32
      , totalFreelistPages := readU32BeSpec bs 36
      , schemaCookie := readU32BeSpec bs 40
      , schemaFormat := readU32BeSpec bs 44
      , defaultPageCacheSize := readU32BeSpec bs 48
      , largestRootBtreePage := readU32BeSpec bs 52
      , textEncoding := readU32BeSpec bs 56
      , userVersion := readU32BeSpec bs 60
      , incrementalVacuumMode := readU32BeSpec bs 64
      , applicationId := readU32BeSpec bs 68
      , versionValidFor := readU32BeSpec bs 92
      , sqliteVersionNumber := readU32BeSpec bs 96 }
    if isValidHeaderSpec h then .ok h else .error .invalidHeader

end VSqlite.Specs
