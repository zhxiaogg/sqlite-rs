/-
  Human-owned formal specification of SQLite3 record serial types and payloads.
  `Real` is the exact binary64 bit pattern; text is uninterpreted database bytes.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.Varint

namespace VSqlite.Specs.Record

/-- SQLite3 record values, preserving exact IEEE bits and raw text bytes. -/
inductive Value where
  | null
  | integer (bits : UInt64)
  | real (bits : UInt64)
  | blob (bytes : List UInt8)
  | text (bytes : List UInt8)
  deriving DecidableEq, Repr

/-- Exact content length in bytes, or `none` for reserved serial types 10 and 11. -/
def serialContentSize (st : Nat) : Option Nat :=
  if st = 0 ∨ st = 8 ∨ st = 9 then some 0
  else if st = 1 then some 1
  else if st = 2 then some 2
  else if st = 3 then some 3
  else if st = 4 then some 4
  else if st = 5 then some 6
  else if st = 6 ∨ st = 7 then some 8
  else if st = 10 ∨ st = 11 then none
  else if st % 2 = 0 then some ((st - 12) / 2) else some ((st - 13) / 2)

/-- Signed integer represented by a 64-bit two's-complement word. -/
def signedBits (bits : UInt64) : Int := bits.toBitVec.toInt

/-- Minimal serial type of an integer represented by its two's-complement bits. -/
def integerSerialType (bits : UInt64) : Nat :=
  let n := signedBits bits
  if n = 0 then 8
  else if n = 1 then 9
  else if -128 ≤ n ∧ n ≤ 127 then 1
  else if -32768 ≤ n ∧ n ≤ 32767 then 2
  else if -8388608 ≤ n ∧ n ≤ 8388607 then 3
  else if -2147483648 ≤ n ∧ n ≤ 2147483647 then 4
  else if -140737488355328 ≤ n ∧ n ≤ 140737488355327 then 5
  else 6

/-- Serial type of an abstract value. -/
def Value.serialType : Value → UInt64
  | .null => 0
  | .integer bits => UInt64.ofNat (integerSerialType bits)
  | .real _ => 7
  | .blob bytes => 12 + 2 * (UInt64.ofNat bytes.length)
  | .text bytes => 13 + 2 * (UInt64.ofNat bytes.length)

/-- Big-endian encoding of the low 64 bits of a natural number. -/
def u64ToBE (bits : UInt64) : List UInt8 :=
  [ (bits >>> 56).toUInt8, (bits >>> 48).toUInt8, (bits >>> 40).toUInt8,
    (bits >>> 32).toUInt8, (bits >>> 24).toUInt8, (bits >>> 16).toUInt8,
    (bits >>> 8).toUInt8, bits.toUInt8 ]

/-- Exact canonical payload bytes of a value, excluding its serial-type varint. -/
def Value.payload : Value → List UInt8
  | .null => []
  | .integer bits =>
      match integerSerialType bits with
      | 1 => [bits.toUInt8]
      | 2 => (u64ToBE bits).drop 6
      | 3 => (u64ToBE bits).drop 5
      | 4 => (u64ToBE bits).drop 4
      | 5 => (u64ToBE bits).drop 2
      | 6 => u64ToBE bits
      | _ => []
  | .real bits => u64ToBE bits
  | .blob bytes | .text bytes => bytes

/-- One checked decode step: exact serial type, body bounds, and value semantics. -/
def decodeValue (st : Nat) (body : List UInt8) : Option (Value × List UInt8) :=
  match serialContentSize st with
  | none => none
  | some size =>
      if size > body.length then none
      else
        let content := body.take size
        let rest := body.drop size
        if st = 0 then some (.null, rest)
        else if 1 ≤ st ∧ st ≤ 6 then
          some (.integer (signExtendBE content), rest)
        else if st = 7 then some (.real (unsignedBE content), rest)
        else if st = 8 then some (.integer 0, rest)
        else if st = 9 then some (.integer 1, rest)
        else if st % 2 = 0 then some (.blob content, rest)
        else some (.text content, rest)
where
  unsignedBE (bs : List UInt8) : UInt64 :=
    bs.foldl (fun n b => (n <<< 8) ||| b.toUInt64) 0
  signExtendBE (bs : List UInt8) : UInt64 :=
    let u := unsignedBE bs
    if bs.length ≥ 8 ∨ bs.headD 0 &&& 0x80 = 0 then u
    else (UInt64.ofInt (-1) <<< (UInt64.ofNat (8 * bs.length))) ||| u

/-- Total record-header parser, returning decoded values and unconsumed body bytes. -/
def decodeValues : List UInt8 → List UInt8 → List Value → Option (List Value × List UInt8)
  | [], body, values => some (values.reverse, body)
  | header, body, values =>
      match specDecodeVarint header with
      | none => none
      | some (st, used) =>
          if used = 0 ∨ used > header.length then none
          else
            match decodeValue st.toNat body with
            | none => none
            | some (value, rest) => decodeValues (header.drop used) rest (value :: values)
  termination_by header _ _ => header.length
  decreasing_by
    simp_wf
    have _hlen : used ≤ header.length := by omega
    have _hdrop := List.length_drop (l := header) (i := used)
    omega

/-- Canonical varint check: SQLite readers accept redundant encodings, but the
    canonical record encoder never emits them and this codec rejects them. -/
def canonicalVarint (header : List UInt8) (value : UInt64) (used : Nat) : Bool :=
  specEncodeVarint value == header.take used && used == (specEncodeVarint value).length

/-- Total abstract decoder for exactly one complete SQLite3 record. -/
def decode (input : List UInt8) : Option (List Value) :=
  match specDecodeVarint input with
  | none => none
  | some (headerSize, used) =>
      if !canonicalVarint input headerSize used ∨ headerSize.toNat < used ∨
          headerSize.toNat > input.length then none
      else
        match decodeValues ((input.take headerSize.toNat).drop used)
          (input.drop headerSize.toNat) [] with
        | none => none
        | some (values, rest) => if rest.isEmpty then some values else none

/-- Header-size varint length including its self-referential size. -/
def headerSize (serialBytes : Nat) : Nat :=
  let varintBytes :=
    if serialBytes ≤ 0x7e then 1
    else if serialBytes ≤ 0x3ffd then 2
    else if serialBytes ≤ 0x1ffffc then 3
    else if serialBytes ≤ 0x0ffffffb then 4
    else if serialBytes ≤ 0x07fffffffa then 5
    else if serialBytes ≤ 0x03fffffffff9 then 6
    else if serialBytes ≤ 0x01fffffffffff8 then 7
    else if serialBytes ≤ 0x00fffffffffffff7 then 8
    else 9
  serialBytes + varintBytes

/-- Canonical SQLite3 record payload encoding. -/
def encode (values : List Value) : List UInt8 :=
  let serials := values.flatMap (fun v => specEncodeVarint v.serialType)
  specEncodeVarint (UInt64.ofNat (headerSize serials.length)) ++ serials ++ values.flatMap Value.payload

end VSqlite.Specs.Record
