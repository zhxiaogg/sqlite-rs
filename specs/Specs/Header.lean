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

/-- Validity invariant for a SQLite3 database header. -/
def isValidHeaderSpec (h : HeaderSpec) : Bool :=
  isValidPageSize h.pageSize &&
  (h.writeVersion == 1 || h.writeVersion == 2) &&
  (h.readVersion == 1 || h.readVersion == 2) &&
  (h.pageSize - h.reservedSpace.toUInt32 ≥ minUsablePageSize) &&
  (h.schemaFormat ≤ 4) &&
  (h.textEncoding == 1 || h.textEncoding == 2 || h.textEncoding == 3)

end VSqlite.Specs
