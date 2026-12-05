import Tests.SighashRandom.RefTx
import BtcLean.Script.Sighash.Legacy

/-!
  # The random `sighash_test`, with a seeded generator

  Bitcoin Core's `sighash_test` (`src/test/sighash_tests.cpp`, v28.0) draws
  50,000 random transactions, script codes, input indices and hash types and
  checks that `SignatureHash` equals its in-test reference `SignatureHashOld`
  on each. Only 500 of those draws were ever dumped (`sighash.json`). This
  file runs the same comparison against the Lean rule: `Sighash.legacy`
  against the transcribed reference (`Tests/SighashRandom/RefTx.lean`), on
  draws made exactly as Core's `RandomTransaction` and `RandomScript` make
  them, in the same order, but from a seeded SplitMix64 generator instead of
  Core's `InsecureRand`. The draws are therefore not Core's draws; the
  distribution and the comparison are Core's.

  The Lean rule reads a decoded `Tx`, so each drawn transaction is serialized
  by the reference serializer and decoded by the repository's codec; a draw
  that does not decode counts as a disagreement.

  The seed is `seed` below. `lake test` runs 50,000 draws, Core's count; the
  build runs the first 200 as `#guard`s. Each run also checks a control: the
  Lean hash under the hash type with bit 30 flipped, which the algorithm
  ignores except in the serialized hash type, must differ from the reference
  on every draw that is not `uint256::ONE`, so a comparison that always
  passed would be caught.

  Checked claims (200 draws in the build, 50,000 under `lake test`):

  * every draw decodes, and `Sighash.legacy` equals `SignatureHashOld` on it;
  * the control differs on every draw whose reference hash is not
    `uint256::ONE`;
  * the draws reach `SIGHASH_NONE`, `SIGHASH_SINGLE`, `SIGHASH_ANYONECANPAY`,
    a script code with `OP_CODESEPARATOR`, and 1 to 4 inputs.
-/

namespace Tests.SighashRandom

open BtcLean BtcLean.Script Tests.ScriptSpend

set_option linter.hashCommand false

/-- The generator's seed (the ASCII bytes of `btclean`). -/
def seed : UInt64 := 0x627463_6c65616e

/-- One SplitMix64 step: the next output and state. -/
def splitMix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- A draw from the generator. -/
abbrev Gen := StateM UInt64

/-- 64 random bits. -/
def rand64 : Gen UInt64 := modifyGet splitMix

/-- `InsecureRand32`. -/
def rand32 : Gen UInt32 := return (← rand64).toUInt32

/-- `InsecureRandBits(bits)`. -/
def randBits (bits : Nat) : Gen Nat := return (← rand64).toNat % 2 ^ bits

/-- `InsecureRandRange(range)`, for `range > 0`. -/
def randRange (range : Nat) : Gen Nat := return (← rand64).toNat % range

/-- `InsecureRandBool`. -/
def randBool : Gen Bool := return (← randBits 1) = 1

/-- `InsecureRand256`: 32 random bytes. -/
def rand256 : Gen (List UInt8) := do
  let mut out := []
  for _ in [0:4] do
    out := out ++ le 8 (← rand64).toNat
  return out

/-- `MAX_MONEY`, 21 million coins in satoshis. -/
def maxMoney : Nat := 2100000000000000

/-- `RandomScript`'s opcode list: `OP_FALSE`, `OP_1`, `OP_2`, `OP_3`,
`OP_CHECKSIG`, `OP_IF`, `OP_VERIF`, `OP_RETURN`, `OP_CODESEPARATOR`. -/
def opList : List UInt8 := [0x00, 0x51, 0x52, 0x53, 0xac, 0x63, 0x65, 0x6a, 0xab]

/-- `RandomScript`: up to nine opcodes from `opList`. -/
def randomScript : Gen (List UInt8) := do
  let ops ← randRange 10
  let mut script := []
  for _ in [0:ops] do
    script := script ++ [opList.getD (← randRange opList.length) 0]
  return script

/-- `RandomTransaction(tx, fSingle)`. -/
def randomTransaction (single : Bool) : Gen RefTx := do
  let version ← rand32
  let lockTime ← do if ← randBool then rand32 else pure 0
  let ins := (← randBits 2) + 1
  let outs ← do if single then pure ins else pure ((← randBits 2) + 1)
  let mut inputs := []
  for _ in [0:ins] do
    let hash ← rand256
    let n ← randBits 2
    let scriptSig ← randomScript
    let sequence ← do if ← randBool then rand32 else pure 0xffffffff
    inputs := inputs ++ [(hash ++ le 4 n, scriptSig, sequence)]
  let mut outputs := []
  for _ in [0:outs] do
    let value ← randRange (maxMoney + 1)
    let scriptPubKey ← randomScript
    outputs := outputs ++ [(UInt64.ofNat value, scriptPubKey)]
  return { version, inputs, outputs, lockTime }

/-- One iteration of `sighash_test`'s loop: the hash type, transaction,
script code and input index, drawn in Core's order. -/
def draw : Gen (UInt32 × RefTx × List UInt8 × Nat) := do
  let hashType ← rand32
  let tx ← randomTransaction (hashType &&& 0x1f = 3)
  let scriptCode ← randomScript
  let nIn ← randRange tx.inputs.length
  return (hashType, tx, scriptCode, nIn)

/-- The outcome of one draw: whether it decoded and the Lean hash equals the
reference, and whether the control differs (or the reference is `ONE`). -/
def compareDraw (d : UInt32 × RefTx × List UInt8 × Nat) : Bool × Bool :=
  let (hashType, tx, scriptCode, nIn) := d
  let reference := signatureHashOld scriptCode tx nIn hashType
  match decodeTxExact tx.serialize with
  | none => (false, false)
  | some decoded =>
    ((Sighash.legacy scriptCode decoded nIn hashType).bytes == reference,
      reference == refOne ||
        (Sighash.legacy scriptCode decoded nIn (hashType ^^^ 0x40000000)).bytes != reference)

/-- The branches a draw exercises: `SIGHASH_NONE`, `SIGHASH_SINGLE`,
`SIGHASH_ANYONECANPAY`, a code separator in the script code, and the input
count. -/
def branches (d : UInt32 × RefTx × List UInt8 × Nat) : Bool × Bool × Bool × Bool × Nat :=
  let (hashType, tx, scriptCode, _) := d
  (hashType &&& 0x1f = 2, hashType &&& 0x1f = 3, hashType &&& 0x80 ≠ 0,
    scriptCode.contains 0xab, tx.inputs.length)

/-- The summary of `count` draws from `seed`: the number of draws, how many
agree, how many controls differ, the draws reaching each of `SIGHASH_NONE`,
`SIGHASH_SINGLE`, `SIGHASH_ANYONECANPAY` and a code separator, the input
counts seen, and the indices of the draws that disagree. -/
def summary (count : Nat) : Nat × Nat × Nat × (Nat × Nat × Nat × Nat) × List Nat × List Nat :=
  Id.run do
    let mut state := seed
    let mut agree := 0
    let mut controls := 0
    let mut noneHits := 0
    let mut single := 0
    let mut acp := 0
    let mut sep := 0
    let mut inputCounts : List Nat := []
    let mut bad : List Nat := []
    for i in [0:count] do
      let (d, s) := draw.run state
      state := s
      let (ok, control) := compareDraw d
      if ok then agree := agree + 1 else bad := i :: bad
      if control then controls := controls + 1
      let (n, si, a, c, ins) := branches d
      if n then noneHits := noneHits + 1
      if si then single := single + 1
      if a then acp := acp + 1
      if c then sep := sep + 1
      unless inputCounts.contains ins do inputCounts := ins :: inputCounts
    return (count, agree, controls, (noneHits, single, acp, sep), inputCounts.mergeSort,
      bad.reverse)

/-- Whether a summary shows full agreement, a control that differs on every
draw, every branch reached, and 1 to 4 inputs. -/
def summaryPasses (s : Nat × Nat × Nat × (Nat × Nat × Nat × Nat) × List Nat × List Nat) : Bool :=
  let (count, agree, controls, (noneHits, single, acp, sep), inputCounts, bad) := s
  agree == count && controls == count && bad.isEmpty && noneHits > 0 && single > 0 && acp > 0 &&
    sep > 0 && inputCounts == [1, 2, 3, 4]

#guard summaryPasses (summary 200)

/-- Run Core's 50,000 draws; `true` when every check passes. -/
def check : IO Bool := do
  let s@(count, agree, controls, (noneHits, single, acp, sep), inputCounts, bad) := summary 50000
  IO.println s!"sighash_test (seeded SplitMix64, seed {seed}): {count} draws, {agree} agree \
    with SignatureHashOld, {controls} controls differ; SIGHASH_NONE {noneHits}, SIGHASH_SINGLE \
    {single}, ANYONECANPAY {acp}, OP_CODESEPARATOR in script code {sep}; input counts \
    {inputCounts}"
  unless bad.isEmpty do IO.eprintln s!"sighash_test: disagreeing draws {bad.take 20}"
  return summaryPasses s && count == 50000

end Tests.SighashRandom
