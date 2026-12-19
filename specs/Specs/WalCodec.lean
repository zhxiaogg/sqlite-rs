/-
  Human-owned formal specification for the SQLite3 WAL header, frame header,
  and cumulative checksum codec (`Specs.WalCodec`).
  Mirrors `crates/vsqlite-core/src/wal_codec.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.Core

namespace VSqlite.Specs.WalCodec

open VSqlite.Specs (Error)

/-- SQLite3 WAL magic number for little-endian checksum word interpretation. -/
def walMagicLE : UInt32 := 0x377f0682

/-- SQLite3 WAL magic number for big-endian checksum word interpretation. -/
def walMagicBE : UInt32 := 0x377f0683

/-- SQLite3 WAL file format version number. -/
def walFormatVersion : UInt32 := 3007000

/-- Size of an encoded SQLite3 WAL header in bytes. -/
def walHeaderSize : Nat := 32

/-- Number of WAL header bytes covered by the header checksum. -/
def walHeaderChecksumPrefixSize : Nat := 24

/-- Size of an encoded SQLite3 WAL frame header in bytes. -/
def walFrameHeaderSize : Nat := 24

/-- Number of WAL frame header bytes covered by the cumulative frame checksum. -/
def walFrameHeaderChecksumPrefixSize : Nat := 8

/-- Endianness used when interpreting 32-bit words in the SQLite3 WAL checksum. -/
inductive WalChecksumEndian where
  | littleEndian
  | bigEndian
  deriving DecidableEq, Repr

/-- Maps a `WalChecksumEndian` to its 32-bit WAL magic number. -/
def WalChecksumEndian.toMagic : WalChecksumEndian → UInt32
  | .littleEndian => walMagicLE
  | .bigEndian => walMagicBE

/-- Parses a 32-bit WAL magic number into its corresponding checksum endianness. -/
def WalChecksumEndian.fromMagic (magic : UInt32) : Except Error WalChecksumEndian :=
  if magic == walMagicLE then
    Except.ok .littleEndian
  else if magic == walMagicBE then
    Except.ok .bigEndian
  else
    Except.error .invalidHeader

/-- Valid SQLite3 database page sizes are powers of two in `[512, 65536]`. -/
def isValidPageSize (ps : UInt32) : Bool :=
  decide (512 ≤ ps.toNat) &&
  decide (ps.toNat ≤ 65536) &&
  ((ps &&& (ps - 1)) == 0)

/-- Encodes a `UInt32` into 4 big-endian bytes. -/
def writeBeU32 (x : UInt32) : List UInt8 :=
  [ ((x >>> 24) &&& 0xff).toUInt8,
    ((x >>> 16) &&& 0xff).toUInt8,
    ((x >>> 8)  &&& 0xff).toUInt8,
    (x &&& 0xff).toUInt8 ]

/-- Decodes 4 big-endian bytes into a `UInt32`. -/
def readBeU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) |||
  (b1.toUInt32 <<< 16) |||
  (b2.toUInt32 <<< 8)  |||
  b3.toUInt32

/-- Decodes 4 little-endian bytes into a `UInt32`. -/
def readLeU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 |||
  (b1.toUInt32 <<< 8)  |||
  (b2.toUInt32 <<< 16) |||
  (b3.toUInt32 <<< 24)

/-- Applies one 8-byte step of the SQLite3 WAL cumulative checksum. -/
def walChecksumStep (state : UInt32 × UInt32) (x0 x1 : UInt32) : UInt32 × UInt32 :=
  let s0 := state.1 + x0 + state.2
  let s1 := state.2 + x1 + s0
  (s0, s1)

/-- Computes the SQLite3 cumulative WAL checksum over an 8-byte-aligned byte list.
    Returns `Except.error Error.corrupt` if the byte list length is not a multiple of 8. -/
def walChecksum : List UInt8 → UInt32 × UInt32 → WalChecksumEndian → Except Error (UInt32 × UInt32)
  | [], init, _ => Except.ok init
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, init, endian =>
    let (x0, x1) := match endian with
      | .littleEndian => (readLeU32 b0 b1 b2 b3, readLeU32 b4 b5 b6 b7)
      | .bigEndian    => (readBeU32 b0 b1 b2 b3, readBeU32 b4 b5 b6 b7)
    walChecksum rest (walChecksumStep init x0 x1) endian
  | _, _, _ => Except.error .corrupt

/-- Decoded 32-byte SQLite3 WAL file header. -/
structure WalHeader where
  endian : WalChecksumEndian
  formatVersion : UInt32
  pageSize : UInt32
  checkpointSeq : UInt32
  salt1 : UInt32
  salt2 : UInt32
  checksum1 : UInt32
  checksum2 : UInt32
  deriving DecidableEq, Repr

/-- Encodes the first 24 bytes of a `WalHeader` in big-endian order. -/
def WalHeader.encodePrefix (h : WalHeader) : List UInt8 :=
  writeBeU32 h.endian.toMagic ++
  writeBeU32 h.formatVersion ++
  writeBeU32 h.pageSize ++
  writeBeU32 h.checkpointSeq ++
  writeBeU32 h.salt1 ++
  writeBeU32 h.salt2

/-- Computes the expected `(checksum1, checksum2)` over a `WalHeader`'s 24-byte prefix. -/
def WalHeader.computeChecksum (h : WalHeader) : Except Error (UInt32 × UInt32) :=
  walChecksum h.encodePrefix (0, 0) h.endian

/-- Predicate characterizing a well-formed, checksum-valid `WalHeader`. -/
def WalHeader.isValid (h : WalHeader) : Bool :=
  (h.formatVersion == walFormatVersion) &&
  isValidPageSize h.pageSize &&
  match h.computeChecksum with
  | Except.ok (c1, c2) => (h.checksum1 == c1) && (h.checksum2 == c2)
  | Except.error _ => false

/-- Encodes a validated 32-byte `WalHeader` in big-endian byte order. -/
def encodeWalHeader (h : WalHeader) : Except Error (List UInt8) :=
  if h.formatVersion != walFormatVersion then
    Except.error .invalidHeader
  else if !isValidPageSize h.pageSize then
    Except.error .invalidHeader
  else
    match h.computeChecksum with
    | Except.error e => Except.error e
    | Except.ok (c1, c2) =>
      if h.checksum1 != c1 || h.checksum2 != c2 then
        Except.error .corrupt
      else
        Except.ok (h.encodePrefix ++ writeBeU32 h.checksum1 ++ writeBeU32 h.checksum2)

/-- Total, panic-free decoder for a 32-byte SQLite3 WAL header. -/
def decodeWalHeader (bytes : List UInt8) : Except Error WalHeader :=
  match bytes with
  | m0 :: m1 :: m2 :: m3 ::
    v0 :: v1 :: v2 :: v3 ::
    p0 :: p1 :: p2 :: p3 ::
    c0 :: c1 :: c2 :: c3 ::
    s10 :: s11 :: s12 :: s13 ::
    s20 :: s21 :: s22 :: s23 ::
    k10 :: k11 :: k12 :: k13 ::
    k20 :: k21 :: k22 :: k23 :: _ =>
    let magic := readBeU32 m0 m1 m2 m3
    match WalChecksumEndian.fromMagic magic with
    | Except.error e => Except.error e
    | Except.ok endian =>
      let formatVersion := readBeU32 v0 v1 v2 v3
      if formatVersion != walFormatVersion then
        Except.error .invalidHeader
      else
        let pageSize := readBeU32 p0 p1 p2 p3
        if !isValidPageSize pageSize then
          Except.error .invalidHeader
        else
          let checkpointSeq := readBeU32 c0 c1 c2 c3
          let salt1 := readBeU32 s10 s11 s12 s13
          let salt2 := readBeU32 s20 s21 s22 s23
          let checksum1 := readBeU32 k10 k11 k12 k13
          let checksum2 := readBeU32 k20 k21 k22 k23
          let hdrPrefix := [m0, m1, m2, m3, v0, v1, v2, v3,
                            p0, p1, p2, p3, c0, c1, c2, c3,
                            s10, s11, s12, s13, s20, s21, s22, s23]
          match walChecksum hdrPrefix (0, 0) endian with
          | Except.error e => Except.error e
          | Except.ok (ec1, ec2) =>
            if checksum1 != ec1 || checksum2 != ec2 then
              Except.error .corrupt
            else
              Except.ok {
                endian := endian
                formatVersion := formatVersion
                pageSize := pageSize
                checkpointSeq := checkpointSeq
                salt1 := salt1
                salt2 := salt2
                checksum1 := checksum1
                checksum2 := checksum2
              }
  | _ => Except.error .unexpectedEof

/-- Decoded 24-byte SQLite3 WAL frame header. -/
structure WalFrameHeader where
  pageNumber : UInt32
  dbSizeAfterCommit : UInt32
  salt1 : UInt32
  salt2 : UInt32
  checksum1 : UInt32
  checksum2 : UInt32
  deriving DecidableEq, Repr

/-- Encodes a 24-byte `WalFrameHeader` in big-endian byte order. -/
def encodeWalFrameHeader (h : WalFrameHeader) : List UInt8 :=
  writeBeU32 h.pageNumber ++
  writeBeU32 h.dbSizeAfterCommit ++
  writeBeU32 h.salt1 ++
  writeBeU32 h.salt2 ++
  writeBeU32 h.checksum1 ++
  writeBeU32 h.checksum2

/-- Total, panic-free decoder for a 24-byte SQLite3 WAL frame header. -/
def decodeWalFrameHeader (bytes : List UInt8) : Except Error WalFrameHeader :=
  match bytes with
  | p0 :: p1 :: p2 :: p3 ::
    d0 :: d1 :: d2 :: d3 ::
    s10 :: s11 :: s12 :: s13 ::
    s20 :: s21 :: s22 :: s23 ::
    k10 :: k11 :: k12 :: k13 ::
    k20 :: k21 :: k22 :: k23 :: _ =>
    Except.ok {
      pageNumber := readBeU32 p0 p1 p2 p3
      dbSizeAfterCommit := readBeU32 d0 d1 d2 d3
      salt1 := readBeU32 s10 s11 s12 s13
      salt2 := readBeU32 s20 s21 s22 s23
      checksum1 := readBeU32 k10 k11 k12 k13
      checksum2 := readBeU32 k20 k21 k22 k23
    }
  | _ => Except.error .unexpectedEof

/-- Verifies a WAL frame's cumulative checksum over its first 8 header bytes and `pageData`. -/
def verifyWalFrameChecksum
    (h : WalFrameHeader)
    (pageData : List UInt8)
    (prev : UInt32 × UInt32)
    (endian : WalChecksumEndian) : Except Error Bool :=
  let framePrefix := writeBeU32 h.pageNumber ++ writeBeU32 h.dbSizeAfterCommit
  match walChecksum framePrefix prev endian with
  | Except.error e => Except.error e
  | Except.ok afterHeader =>
    match walChecksum pageData afterHeader endian with
    | Except.error e => Except.error e
    | Except.ok (c1, c2) => Except.ok ((c1 == h.checksum1) && (c2 == h.checksum2))

end VSqlite.Specs.WalCodec
