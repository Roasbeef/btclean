import BtcLean.Impl.ISA.Spend.SequenceSpends
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureEntry
import BtcLean.Impl.ISA.X86.VerifySequencePool

/-!
  # Four concrete machines for a selected locking script

  Both clients receive the same empty scriptSig, locking bytes
  and zero flags. No cryptographic calls occur. The two btcd
  constructors receive the selected input index and count. Core
  observes just the script arguments on this path.

  Checked claims:
  * For one through 1,000 nonempty pushes all four machines
    return the truth value of the last payload.
  * The first excess push rejects on all four machines.
  * Block weight suffices for the transaction layout bound.
-/

namespace BtcLean.Impl.ISA.Spend.SequenceFixture

open Tokenizer (word)

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {bytes : List UInt8} {tokens : List Script.Token}

open RV64.VerifySequenceFixture RV64.VerifySequencePool in
/-- The RV64 verifier returns through its original caller after
the final truth test or the first depth error. -/
def CoreRV64 (bytes : List UInt8) (tokens : List Script.Token) (verdict : Bool) : Prop :=
  if tokens.length ≤ 1000 then
    RV64.Verify.SequenceRun permissions live live respond (memory bytes) regs 0
      RV64.VerifyWitness.sp RV64.VerifyWitness.low RV64.VerifyWitness.fill 0x5300 tokens verdict
  else
    RV64.Verify.ExcessRun permissions live live respond (memory bytes) regs 0
      RV64.VerifyWitness.sp RV64.VerifyWitness.low RV64.VerifyWitness.fill 0x5300 tokens verdict

open X86.Verify.SequencePool in
/-- The x86-64 verifier reads the same external script and returns
the indicated verdict after destroying its stack. -/
def CoreX86 (bytes : List UInt8) (tokens : List Script.Token) (verdict : Bool) : Prop :=
  if tokens.length ≤ 1000 then
    X86.Verify.SequenceRun permissions live live respond (memory bytes) registers .unknown 0
      X86.VerifyWitness.sp X86.VerifyWitness.low 0x6000 0x5000 move data
      (data + word bytes.length) bytes tokens verdict
  else
    X86.Verify.ExcessRun permissions live live respond (memory bytes) registers .unknown 0
      X86.VerifyWitness.sp X86.VerifyWitness.low 0x6000 0x5000 move data
      (data + word bytes.length) bytes tokens verdict

/-- Both constructors and both verifiers return one common verdict. -/
def FourRuns (i count : Nat) (bytes : List UInt8) (tokens : List Script.Token)
    (verdict : Bool) : Prop :=
  Runs i count bytes tokens verdict ∧ CoreRV64 bytes tokens verdict ∧ CoreX86 bytes tokens verdict

/-- Given the selected spend and script bounds alone, all four linked
machines return scriptCheck. At depth 1,001 they reject even a true
top item. Otherwise the last push determines the result. -/
theorem agree_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    Script.scriptCheck .none coins i tx =
        (decide (tokens.length ≤ 1000) && pushTruth tokens) ∧
      FourRuns i tx.body.inputs.val.length bytes tokens (Script.scriptCheck .none coins i tx) := by
  cases bytes with
  | nil => cases nonempty
  | cons op tail =>
    have valid := (List.getElem?_eq_some_iff.mp selected).choose
    have ok := RV64.EngineWitness.Sequence.ordered valid fit small
    by_cases depth : tokens.length ≤ 1000
    · obtain ⟨v, eq, value, go, rv, x⟩ :=
        agree_pushSequence (flags := .none) ordered selected spent sig pk seq small depth
          (RV64.EngineWitness.Sequence.entry ok valid fit)
          (X86.EngineWitness.Sequence.entry valid fit small)
          (RV64.EngineWitness.Sequence.machine valid fit seq small (by omega))
          (X86.EngineWitness.Sequence.machine valid fit seq small (by omega))
          (RV64.VerifySequenceFixture.entry seq small limit _)
          (X86.Verify.SequencePool.entry seq small limit _)
      subst v
      refine ⟨?_, ?_⟩
      · simpa [depth, Script.Flags.none] using value
      · simp only [FourRuns, Runs, CoreRV64, CoreX86, ite_eq_left depth]
        exact ⟨go, rv, x⟩
    · have excess : tokens.length = 1001 := by omega
      obtain ⟨v, eq, value, _, go, rv, x⟩ :=
        agree_pushSequenceOverLimit (flags := .none) ordered selected spent sig pk seq small excess
          (RV64.EngineWitness.Sequence.entry ok valid fit)
          (X86.EngineWitness.Sequence.entry valid fit small)
          (RV64.EngineWitness.Sequence.limitMachine valid fit seq small excess)
          (X86.EngineWitness.Sequence.limitMachine valid fit seq small excess)
          (RV64.VerifySequenceFixture.entryLimit seq small limit _)
          (X86.Verify.SequencePool.entryLimit seq small limit _)
      subst v
      refine ⟨?_, ?_⟩
      · simpa [depth] using value
      · simp only [FourRuns, Runs, CoreRV64, CoreX86, ite_eq_right depth]
        exact ⟨go, rv, x⟩

/-- In a block within the weight limit, any selected input with
these scripts admits all four runs with the same scriptCheck result
and no further machine or input-count hypotheses. -/
theorem agree_four_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    FourRuns i tx.body.inputs.val.length bytes tokens (Script.scriptCheck .none coins i tx) :=
  (agree_four (count_of_weight weight member) ordered selected spent sig pk seq small
    nonempty limit).2

end BtcLean.Impl.ISA.Spend.SequenceFixture
