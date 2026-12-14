import BtcLean.Impl.ISA.RV64.EngineWitnessLockedEqual
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigLoaded

/-!
  # The selected RV64 constructor through the matching comparison

  Checked claims:
  * A matching hash leads from the reached comparison operands
    through the checked EQUALVERIFY return to the next Step.
  * The original transaction and both script headers remain intact
    through dispatch to the mapped CHECKSIG handler.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The active handler starts after the actual charged read. -/
theorem FromConstructor.checkSig (held : FromConstructor m i sig h z.mem)
    (call : CheckSigCall m i sig h signature key z a) : FromConstructor m i sig h a.mem := by
  obtain ⟨_, read, _, mem⟩ := call.2.1.1
  exact held.charge read mem

/-- For a matching commitment the two pops, comparison and bit verification
lead to CHECKSIG with the original two items and selected constructor fields. -/
theorem checkSigHolding (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    CheckSigThroughIn m i sig h signature key (fun a => FromConstructor m i sig h a.mem) := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  have env := (DigestLayout.setupIn ok).1
  have image := DigestLayout.imageIn ok
  have code := DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel))
  have jump := DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel))
  apply EqualThroughIn.continueWith (equalHolding valid fit unlock size ok)
  intro w v call loaded guard held
  obtain ⟨t, first⟩ := call.commitment loaded guard
  obtain ⟨back, second⟩ := first.digest call loaded guard
  obtain ⟨s, seen⟩ := second.compare call.2.2.2.2.1 loaded
  obtain ⟨out, placed⟩ := seen.place call loaded env
  obtain ⟨u, test⟩ := placed.test call loaded (verifyFieldsIn ok) guard
  refine ⟨s, out, u, ?_⟩
  intro left right
  obtain ⟨y, done⟩ := test.finish test.branch left right
  obtain ⟨result, run⟩ := done.leave call jump code
  obtain ⟨z, ready, store⟩ := run.advanceStore done same call env images image ctx size
  obtain ⟨a, entered⟩ := ready.dispatch (ready.nextByte ctx size) env images image ctx
    code jump size
  refine ⟨y, result, z, a, done, run, ready, entered, entered.loadedIn ok,
    FromConstructor.checkSig ?_ entered⟩
  rw [store, run.2.2.2.2.1]
  exact (held.throughHash done.higher).index _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
