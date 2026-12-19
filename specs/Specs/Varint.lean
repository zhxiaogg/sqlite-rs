/-
  Human-owned formal specification of SQLite3 1–9 byte varints.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/

namespace VSqlite.Specs

/-- Canonical encoded byte length (`1..=9`) of a 64-bit unsigned integer as a SQLite3 varint. -/
def varintEncodedLen (v : UInt64) : Nat :=
  if v ≤ 0x7f then 1
  else if v ≤ 0x3fff then 2
  else if v ≤ 0x1fffff then 3
  else if v ≤ 0x0fffffff then 4
  else if v ≤ 0x07ffffffff then 5
  else if v ≤ 0x03ffffffffff then 6
  else if v ≤ 0x01ffffffffffff then 7
  else if v ≤ 0x00ffffffffffffff then 8
  else 9

/-- Canonical SQLite3 varint encoding of a 64-bit unsigned integer into 1..=9 bytes. -/
def specEncodeVarint (v : UInt64) : List UInt8 :=
  if v ≤ 0x7f then
    [v.toUInt8]
  else if v ≤ 0x3fff then
    [(((v >>> 7) &&& 0x7f).toUInt8 ||| 0x80), (v &&& 0x7f).toUInt8]
  else if v ≤ 0x1fffff then
    [ (((v >>> 14) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 7) &&& 0x7f).toUInt8 ||| 0x80)
    , (v &&& 0x7f).toUInt8 ]
  else if v ≤ 0x0fffffff then
    [ (((v >>> 21) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 14) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 7) &&& 0x7f).toUInt8 ||| 0x80)
    , (v &&& 0x7f).toUInt8 ]
  else if v ≤ 0x07ffffffff then
    [ (((v >>> 28) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 21) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 14) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 7) &&& 0x7f).toUInt8 ||| 0x80)
    , (v &&& 0x7f).toUInt8 ]
  else if v ≤ 0x03ffffffffff then
    [ (((v >>> 35) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 28) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 21) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 14) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 7) &&& 0x7f).toUInt8 ||| 0x80)
    , (v &&& 0x7f).toUInt8 ]
  else if v ≤ 0x01ffffffffffff then
    [ (((v >>> 42) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 35) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 28) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 21) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 14) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 7) &&& 0x7f).toUInt8 ||| 0x80)
    , (v &&& 0x7f).toUInt8 ]
  else if v ≤ 0x00ffffffffffffff then
    [ (((v >>> 49) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 42) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 35) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 28) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 21) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 14) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 7) &&& 0x7f).toUInt8 ||| 0x80)
    , (v &&& 0x7f).toUInt8 ]
  else
    [ (((v >>> 57) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 50) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 43) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 36) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 29) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 22) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 15) &&& 0x7f).toUInt8 ||| 0x80)
    , (((v >>> 8) &&& 0x7f).toUInt8 ||| 0x80)
    , (v &&& 0xff).toUInt8 ]

/-- Recursive step for SQLite3 varint decoding (bytes 0..=7 carry 7 bits + continuation flag;
    byte 8 carries all 8 bits). -/
def specDecodeVarintAux : Nat → UInt64 → List UInt8 → Option (UInt64 × Nat)
  | _, _, [] => none
  | 8, acc, b :: _ =>
      some ((acc <<< 8) ||| b.toUInt64, 9)
  | idx, acc, b :: rest =>
      let acc' := (acc <<< 7) ||| (b &&& 0x7f).toUInt64
      if b < 0x80 then
        some (acc', idx + 1)
      else
        specDecodeVarintAux (idx + 1) acc' rest

/-- Total abstract SQLite3 varint decoder over an arbitrary byte list. -/
def specDecodeVarint (bs : List UInt8) : Option (UInt64 × Nat) :=
  specDecodeVarintAux 0 0 bs

end VSqlite.Specs
