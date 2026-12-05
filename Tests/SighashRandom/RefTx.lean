import Tests.ScriptSpend.Harness
import BtcLean.Crypto.Sha256

/-!
  # Core's reference legacy signature hash (`SignatureHashOld`)

  Bitcoin Core's `src/test/sighash_tests.cpp` (v28.0) keeps a copy of the
  original `SignatureHash` as `SignatureHashOld` and compares the production
  function with it on random transactions. This module transcribes that
  reference, line for line, over a plain transaction record: it copies the
  transaction, deletes `OP_CODESEPARATOR` from the script code with its own
  `FindAndDelete`, blanks the other inputs' scriptSigs, applies the
  `SIGHASH_NONE`, `SIGHASH_SINGLE` and `SIGHASH_ANYONECANPAY` rules to the
  copy, then serializes the copy and the hash type and hashes them. It shares
  nothing with `Sighash.legacy` except SHA-256: the record, the serializer,
  the tokenizer and `FindAndDelete` are written here from the C++.

  Test code only; it is compared with the Lean rule in
  `Tests/SighashRandom.lean`.
-/

namespace Tests.SighashRandom

open Tests.ScriptSpend

/-- A transaction as `CMutableTransaction` holds it, without witnesses. -/
structure RefTx where
  /-- `version`. -/
  version : UInt32
  /-- `vin`: the 36-byte outpoint, the scriptSig and `nSequence` of each input. -/
  inputs : List (List UInt8 × List UInt8 × UInt32)
  /-- `vout`: `nValue` (as its 64-bit two's-complement bits) and the
  scriptPubKey of each output. -/
  outputs : List (UInt64 × List UInt8)
  /-- `nLockTime`. -/
  lockTime : UInt32

/-- The legacy serialization (`TX_NO_WITNESS`) of a transaction record. -/
def RefTx.serialize (tx : RefTx) : List UInt8 :=
  le 4 tx.version.toNat ++ compact tx.inputs.length ++
    (tx.inputs.map fun (outpoint, scriptSig, sequence) =>
      outpoint ++ prefixed scriptSig ++ le 4 sequence.toNat).flatten ++
    compact tx.outputs.length ++
    (tx.outputs.map fun (value, scriptPubKey) =>
      le 8 value.toNat ++ prefixed scriptPubKey).flatten ++
    le 4 tx.lockTime.toNat

/-- The number of bytes `CScript::GetOp` consumes for the operation at the
start of `script`, or `none` if it fails (a push that runs past the end). -/
def getOpLength : List UInt8 → Option Nat
  | [] => none
  | op :: rest =>
    let push (lengthBytes : Nat) : Option Nat :=
      if rest.length < lengthBytes then none
      else
        let size := ((rest.take lengthBytes).zipIdx.map fun (b, i) => b.toNat <<< (8 * i)).sum
        if rest.length - lengthBytes < size then none else some (1 + lengthBytes + size)
    if op.toNat ≤ 0x4b then
      if rest.length < op.toNat then none else some (1 + op.toNat)
    else if op = 0x4c then push 1
    else if op = 0x4d then push 2
    else if op = 0x4e then push 4
    else some 1

/-- The inner `while` of Core's `FindAndDelete`: drop `pattern` from the front
of `s` as long as it is a prefix, at most `n` times. -/
def skipPattern (pattern : List UInt8) : Nat → List UInt8 → List UInt8
  | 0, s => s
  | n + 1, s =>
    if pattern ≠ [] ∧ pattern <+: s then skipPattern pattern n (s.drop pattern.length) else s

/-- Core's `FindAndDelete` loop, from position `pc` with `pc2` the start of
the pending copy: copy `[pc2, pc)`, skip every occurrence of `pattern` at
`pc`, then read the next operation; when the read fails, copy the rest from
`pc2`. `fuel` bounds the operations read. -/
def findAndDeleteLoop (pattern : List UInt8) :
    Nat → List UInt8 → List UInt8 → List UInt8 → List UInt8
  | 0, _, pending, result => result ++ pending
  | fuel + 1, script, pending, result =>
    -- `pending` is `[pc2, end)` and `script` is `[pc, end)`; copy `[pc2, pc)`.
    let result := result ++ pending.take (pending.length - script.length)
    let script := skipPattern pattern script.length script
    match getOpLength script with
    | none => result ++ script
    | some n => findAndDeleteLoop pattern fuel (script.drop n) script result

/-- Core's `FindAndDelete(script, pattern)`: `script` with every occurrence
of `pattern` that starts at an operation boundary removed. -/
def refFindAndDelete (script pattern : List UInt8) : List UInt8 :=
  if pattern = [] then script
  else findAndDeleteLoop pattern (script.length + 1) script script []

/-- `uint256::ONE` as its 32 stored bytes. -/
def refOne : List UInt8 := 1 :: List.replicate 31 0

/-- Core's `SignatureHashOld(scriptCode, txTo, nIn, nHashType)`
(`sighash_tests.cpp:26-83`, v28.0), as the 32 stored bytes of the hash. -/
def signatureHashOld (scriptCode : List UInt8) (txTo : RefTx) (nIn : Nat) (nHashType : UInt32) :
    List UInt8 := Id.run do
  if txTo.inputs.length ≤ nIn then return refOne
  -- In case concatenating two scripts ends up with two codeseparators, or an
  -- extra one at the end, this prevents all those possible incompatibilities.
  let scriptCode := refFindAndDelete scriptCode [0xab]
  -- Blank out other inputs' signatures.
  let mut vin := txTo.inputs.zipIdx.map fun ((outpoint, _, sequence), i) =>
    (outpoint, if i = nIn then scriptCode else [], sequence)
  let mut vout := txTo.outputs
  let base := nHashType &&& 0x1f
  if base = 2 then
    -- Wildcard payee; let the others update at will.
    vout := []
    vin := vin.zipIdx.map fun ((o, s, q), i) => (o, s, if i ≠ nIn then 0 else q)
  else if base = 3 then
    -- Only lock in the output at the same index as the input.
    let nOut := nIn
    if vout.length ≤ nOut then return refOne
    vout := (vout.take (nOut + 1)).zipIdx.map fun (out, i) =>
      if i < nOut then (0xffffffffffffffff, []) else out
    vin := vin.zipIdx.map fun ((o, s, q), i) => (o, s, if i ≠ nIn then 0 else q)
  -- Blank out other inputs completely.
  if nHashType &&& 0x80 ≠ 0 then
    vin := (vin[nIn]?).toList
  let txTmp : RefTx := { txTo with inputs := vin, outputs := vout }
  return BtcLean.Sha256.sha256d (txTmp.serialize ++ le 4 nHashType.toNat)

end Tests.SighashRandom
