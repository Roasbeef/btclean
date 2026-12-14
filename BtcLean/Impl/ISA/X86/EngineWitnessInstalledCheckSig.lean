import BtcLean.Impl.ISA.X86.EngineWitnessInstalledEqual
import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigPopped

/-!
  # Reaching CHECKSIG from the installed x86-64 transaction

  Checked claims:
  * The successful comparison and renewed Step preserve the constructor.
  * Every earlier choice of service scratch reaches the same CHECKSIG
    instruction with both of its original inputs and the loaded text.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- EQUALVERIFY only mutates engine fields outside the fixed set. The
caller returns to the measured Step with the same two script headers. -/
theorem FromConstructor.compared (fixed : FromConstructor m i sig h s.mem)
    (test : TestedEqual m sig h signature key s t v u)
    (done : VerifiedEqual m sig h signature key u y left right)
    (run : EqualReturns y result) : FromConstructor m i sig h result.mem := by
  rw [run.memory]
  apply fixed.after
  intro a n read
  refine done.higher test a n (read.held (priorSpan (by decide)) (priorSpan (by decide)))
    (read.apart ?_ ?_) read.dup.2.2.2.2.2.1
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The loaded, reached CHECKSIG invocation retains both constructor objects.
The continuation may use its caller and the protected program image. -/
def CheckSigThroughIn (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  EqualThroughIn m i sig h signature key fun _ u =>
    ∀ left right : Memory, ∃ y result z a, VerifiedEqual m sig h signature key u y left right ∧
      EqualReturns y result ∧ CheckReady m sig h signature key result z ∧
      CheckSigCall m sig h signature key z a ∧ CheckSigCode a.mem ∧
      FromConstructor m i sig h a.mem ∧ post a

/-- A continuation may inspect the reached handler's caller without
reselecting the preceding services or the two unlocking operands. -/
theorem CheckSigThroughIn.continueWith {P Q : State → Prop}
    (reach : CheckSigThroughIn m i sig h signature key P)
    (step : ∀ z a, CheckSigCall m sig h signature key z a → CheckSigCode a.mem →
      FromConstructor m i sig h a.mem → P a → Q a) :
    CheckSigThroughIn m i sig h signature key Q := by
  apply EqualThroughIn.continueWith reach
  intro _ _ _ _ _ _ _ _ _ _ prior left right
  obtain ⟨y, result, z, a, done, ret, check, call, code, fixed, before⟩ := prior left right
  exact ⟨y, result, z, a, done, ret, check, call, code, fixed, step z a call code fixed before⟩

/-- A match reaches the linked handler with its guard, code and both
slices, while retaining the selected input and engine fields. -/
theorem installedCheckSig
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    CheckSigThroughIn m i sig h signature key (fun _ => True) := by
  obtain ⟨src, ctx⟩ := installedInputs unlock size ok
  have env := DigestLayout.setupIn ok
  have images := DigestLayout.executeCodeIn ok
  have image := DigestLayout.parserIn ok
  have dispatch := DigestLayout.dispatchCodeIn ok
  apply EqualThroughIn.continueWith (installedEqual valid fit unlock size ok)
  intro _ _ _ _ _ _ origin call fixed test branch left right
  obtain ⟨y, ret⟩ := test.resume branch (equalCodeIn ok) (verifyFieldsIn ok)
    (DigestLayout.dropCodeIn ok) left right
  have done := test.finish ret src
  obtain ⟨result, run⟩ := done.leave test call dispatch
  have fields := run.input done test call env image ctx
  obtain ⟨z, check, frame⟩ := run.advanceFramed done same fields origin env images image
    src ctx size call.2.1
  obtain ⟨a, entry⟩ := check.dispatch (check.nextByte ctx size) origin
    env images image src ctx dispatch size
  obtain ⟨_, _, path, _, jump, _, handler⟩ := entry.1
  have prior := (fixed.compared test done run).push frame
  exact ⟨y, result, z, a, done, run, check, entry, entry.loadedIn ok,
    prior.handler path jump handler, trivial⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
