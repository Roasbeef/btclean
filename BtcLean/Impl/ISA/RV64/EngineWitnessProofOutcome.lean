import BtcLean.Impl.ISA.RV64.EngineWitnessProofAccept

/-!
  # The public result follows either measured CHECKSIG outcome

  Checked claims:
  * Only the false path converts ErrEvalFalse.
  * Both public returns pop the checked result and preserve the nil-test observation.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

variable {result : State} {count : Nat} {verdict : Bool}

/-- Both arms retire the actual public return and empty the stack.
The true item survives the return, and the false arm must also box
error ten after the earlier conversion for DropN. -/
def ProofOutcome (m : Memory) (verdict : Bool) (result t : State) : Prop :=
  ∃ before,
    (if verdict then ViaConversion permissions (prior 5) respond
        (btcdRV64DropNBase + 82) 28 0x5b0457 46 result before
     else ViaErrors permissions (prior 5) (prior 5) respond result before) ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep permissions before t ∧
    PushReturned live m old (window 0) 0x5000 0x6000 0 verdict t ∧
    (verdict = true → t.mem acceptedPtr = 1)

/-- The checked last Step consumes exactly the published item. Its
truth value survives the loop and the final Execute return. -/
theorem ProofStep.finishWith {init : Nat → Word} {bits : Word}
    (state : ProofStep m i sig h verdict a e f result init bits)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) : ∃ t, ProofOutcome m verdict result t := by
  cases verdict with
  | false =>
    obtain ⟨before, t, run, dec, last, reject⟩ := state.negativeWith.rejectWith ok size
    exact ⟨t, before, run, dec, last, reject, by simp⟩
  | true =>
    obtain ⟨before, t, run, dec, last, accept, byte⟩ := state.acceptWith ok size
    exact ⟨t, before, run, dec, last, accept, fun _ => byte⟩

/-- The public return agrees with either verdict when all flags are clear. -/
theorem ProofStep.finish (state : ProofStep m i sig h verdict a e f result)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) : ∃ t, ProofOutcome m verdict result t :=
  state.finishWith ok size

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
