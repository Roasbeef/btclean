import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWit
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWit
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureWitness
import BtcLean.Impl.ISA.X86.VerifySequencePoolWitness
import BtcLean.Impl.ISA.Spend.SequenceWitnessBound
import BtcLean.Impl.ISA.Spend.SequenceBound

/-!
  # Four returns with witness verification on a non-witness script

  These nonempty data pushes form neither a P2SH template nor a
  witness program. If a witness is supplied, btcd rejects it in
  NewEngine. Core runs the script first, so stack and truth errors
  may take priority. The Boolean verdict is the same.

  Checked claims:
  * With P2SH and WITNESS set, all four machines accept exactly
    when the depth is legal, the top is true and the witness is empty.
  * The block weight bounds both input and witness counts.
-/

namespace BtcLean.Impl.ISA.Spend.SequenceWitnessFields

open Tokenizer (word)
open Core.SequenceWitness (flags)
open RV64.EngineWitness (old live)

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {bytes : List UInt8} {tokens : List Script.Token}

/-- Both btcd constructors reject a nonempty witness. With an empty
witness both engines execute through the depth check. -/
def BtcdRuns (i count : Nat) (bytes : List UInt8) (tokens : List Script.Token)
    (w : List (List UInt8)) (verdict : Bool) : Prop :=
  let mr := RV64.EngineWitness.SequenceWit.memory i count w.length bytes
  let mx := X86.EngineWitness.SequenceWit.memory i count w.length bytes
  let rr := RV64.EngineWitness.SequenceWit.regs i bytes
  let rx := X86.EngineWitness.SequenceWit.regs i bytes
  if !w.isEmpty then
    RV64.NewEngine.UnexpectedVerdict RV64.EngineWitness.permissions live RV64.EngineWitness.respond
      mr rr old verdict ∧
    X86.NewEngine.UnexpectedVerdict X86.EngineWitness.permissions live X86.EngineWitness.respond
      mx rx .unknown old 0 0 0 w.length verdict
  else if tokens.length ≤ 1000 then
    RV64.Execute.PushSequenceRun RV64.EngineWitness.permissions live RV64.EngineWitness.respond
      mr rr old 0 0 0x5000 tokens.length verdict ∧
    X86.Execute.PushSequenceRun X86.EngineWitness.permissions live X86.EngineWitness.respond
      mx rx .unknown old 0 0 0 0x5000 tokens.length verdict
  else
    RV64.Execute.PushOverLimitRun RV64.EngineWitness.permissions live RV64.EngineWitness.respond
      mr rr old 0 0 0x5000 bytes tokens verdict ∧
    X86.Execute.PushOverLimitRun X86.EngineWitness.permissions live X86.EngineWitness.respond
      mx rx .unknown old 0 0 0 0x5000 bytes tokens verdict

open RV64.VerifySequenceFixture.Witness RV64.VerifySequencePool in
/-- The RV64 verifier receives the matching witness cursors and
releases all allocated stack items before returning. -/
def CoreRV64 (bytes : List UInt8) (tokens : List Script.Token) (empty verdict : Bool) : Prop :=
  if tokens.length ≤ 1000 then
    RV64.Verify.SequenceRun permissions RV64.VerifySequenceFixture.live
      RV64.VerifySequenceFixture.live respond (memory bytes empty) regs 0
      RV64.VerifyWitness.sp RV64.VerifyWitness.low RV64.VerifyWitness.fill 0x5300 tokens verdict
  else
    RV64.Verify.ExcessRun permissions RV64.VerifySequenceFixture.live
      RV64.VerifySequenceFixture.live respond (memory bytes empty) regs 0
      RV64.VerifyWitness.sp RV64.VerifyWitness.low RV64.VerifyWitness.fill 0x5300 tokens verdict

open X86.Verify.SequencePool in
/-- The x86-64 verifier receives the same locking bytes and the
same witness presence bit as the RV64 verifier. -/
def CoreX86 (bytes : List UInt8) (tokens : List Script.Token) (empty verdict : Bool) : Prop :=
  if tokens.length ≤ 1000 then
    X86.Verify.SequenceRun permissions X86.Verify.SequencePool.live X86.Verify.SequencePool.live
      respond (Witness.memory bytes empty) Witness.registers .unknown 0
      X86.VerifyWitness.sp X86.VerifyWitness.low 0x6000 0x5000 move data
      (data + word bytes.length) bytes tokens verdict
  else
    X86.Verify.ExcessRun permissions X86.Verify.SequencePool.live X86.Verify.SequencePool.live
      respond (Witness.memory bytes empty) Witness.registers .unknown 0
      X86.VerifyWitness.sp X86.VerifyWitness.low 0x6000 0x5000 move data
      (data + word bytes.length) bytes tokens verdict

/-- Both clients on both targets return the same bit for the selected
locking script and witness. -/
def FourRuns (i count : Nat) (bytes : List UInt8) (tokens : List Script.Token)
    (w : List (List UInt8)) (verdict : Bool) : Prop :=
  BtcdRuns i count bytes tokens w verdict ∧ CoreRV64 bytes tokens w.isEmpty verdict ∧
    CoreX86 bytes tokens w.isEmpty verdict

/-- Under P2SH and WITNESS, all four executions of the selected
spend agree with scriptCheck. Acceptance requires legal depth,
a true final item and an empty witness. -/
theorem agree_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (fits : (tx.inputWitness i).length < 2 ^ 63)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    Script.scriptCheck flags coins i tx =
        (decide (tokens.length ≤ 1000) && pushTruth tokens && (tx.inputWitness i).isEmpty) ∧
      FourRuns i tx.body.inputs.val.length bytes tokens (tx.inputWitness i)
        (Script.scriptCheck flags coins i tx) := by
  cases bytes with
  | nil => cases nonempty
  | cons op tail =>
    have valid := (List.getElem?_eq_some_iff.mp selected).choose
    by_cases depth : tokens.length ≤ 1000
    · obtain ⟨v, eq, value, go, rv, x⟩ :=
        agree_pushSequence (flags := flags) ordered selected spent sig pk seq small depth
          (RV64.EngineWitness.SequenceWit.entry valid fit small _)
          (X86.EngineWitness.SequenceWit.entry valid fit small _)
          (RV64.EngineWitness.SequenceWit.machine (flags := flags) valid fit seq small
            (by omega) rfl rfl _ fits)
          (X86.EngineWitness.SequenceWit.machine (flags := flags) valid fit seq small
            (by omega) rfl rfl _ fits)
          (RV64.VerifySequenceFixture.Witness.entry seq small limit _)
          (X86.Verify.SequencePool.Witness.entry seq small limit _)
      subst v
      refine ⟨?_, ?_⟩
      · simpa [depth, flags] using value
      · simp only [FourRuns, BtcdRuns, CoreRV64, CoreX86, ite_eq_left depth]
        exact ⟨go, rv, x⟩
    · have excess : tokens.length = 1001 := by omega
      obtain ⟨v, eq, value, _, go, rv, x⟩ :=
        agree_pushSequenceOverLimit (flags := flags) ordered selected spent sig pk seq small excess
          (RV64.EngineWitness.SequenceWit.entry valid fit small _)
          (X86.EngineWitness.SequenceWit.entry valid fit small _)
          (RV64.EngineWitness.SequenceWit.limitMachine (flags := flags) valid fit seq small
            excess rfl rfl _ fits)
          (X86.EngineWitness.SequenceWit.limitMachine (flags := flags) valid fit seq small
            excess rfl rfl _ fits)
          (RV64.VerifySequenceFixture.Witness.entryLimit seq small limit _)
          (X86.Verify.SequencePool.Witness.entryLimit seq small limit _)
      subst v
      refine ⟨?_, ?_⟩
      · simpa [depth] using value
      · simp only [FourRuns, BtcdRuns, CoreRV64, CoreX86, ite_eq_right depth]
        exact ⟨go, rv, x⟩

/-- Membership in a block within the weight limit suffices for
both count bounds, leaving only the selected spend and script facts. -/
theorem agree_four_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    FourRuns i tx.body.inputs.val.length bytes tokens (tx.inputWitness i)
      (Script.scriptCheck flags coins i tx) :=
  (agree_four (SequenceFixture.count_of_weight weight member) (count_of_weight weight member i)
    ordered selected spent sig pk seq small nonempty limit).2

end BtcLean.Impl.ISA.Spend.SequenceWitnessFields
