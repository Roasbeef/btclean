import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierStored
import BtcLean.Impl.ISA.RV64.ExecuteNilObserve

/-!
  # Returning false from RV64 btcd after both parser failure routes

  Checked claims:
  * Both terminal conversion calls have their installed code and data.
  * A final false slot reaches the checked public return with error 10,
    a false nil test and no remaining stack item.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {e f result : State} {count : Nat}

/-- The selected caller contains the final method, pop and error
conversion images at their original linked addresses. -/
theorem terminalImages (ok : Segment.Installed m
    (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    DropImages permissions live old m ∧ CheckImages permissions live old m :=
  ⟨⟨DigestLayout.reloadIn ok 42 rfl (text 35 rfl (by decide +kernel)),
    DigestLayout.reloadIn ok 18 rfl (text 22 rfl (by decide +kernel)),
    DigestLayout.reloadIn ok 11 rfl (text 18 rfl (by decide +kernel)),
    DigestLayout.reloadIn ok 55 rfl (descriptor 43 rfl (by decide +kernel))⟩,
   ⟨DigestLayout.reloadIn ok 27 rfl (text 25 rfl (by decide +kernel)),
    DigestLayout.reloadIn ok 40 rfl (text 33 rfl (by decide +kernel)),
    DigestLayout.reloadIn ok 41 rfl (text 34 rfl (by decide +kernel))⟩⟩

/-- From Step's depth check, the checked path through both error
conversions ends at the public Execute RET with a non-nil error. -/
def VerifierRejected (m : Memory) (result : State) : Prop :=
  ∃ before t, ViaErrors permissions (prior 5) (prior 5) respond result before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep permissions before t ∧
    PushReturned live m old (window 0) 0x5000 0x6000 0 false t

/-- The selected receiver's terminal depth and cursor tests succeed.
DropN returns, the real nil item pops false, and error 10 propagates
through the condition check, execution loop and public return. -/
theorem SigStep.rejectWith {init : Nat → Word} {bits : Word}
    (state : SigStep m i sig h a e f result init bits)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) : VerifierRejected m result := by
  let r := Split.regs i (Script.payToPubKeyHashScript h)
  obtain ⟨_, _, _, after, nil, _, ⟨_, _, _, _, success⟩, ctrl⟩ := state
  have single := after.nilData nil ctrl success
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  obtain ⟨drop, checks⟩ := terminalImages ok
  have env := (DigestLayout.setupIn ok).1
  have image := DigestLayout.imageIn ok
  have engine := (returnedFrame success).engine
  have frame : Clear old (window 0) 440 := clear (by decide) (by decide)
  have item : Clear old (window 2) 24 := clear (by decide) (by decide)
  have gap : DisjointRead (window 2) 24 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have support := frameAccess image ctx
  nth_rw 1 [← keyHashLength size] at after
  obtain ⟨u, run, pc, top, g, dropped⟩ :=
    after.nilDrop (r := r) single engine ctx env images image drop frame item
      gap stackClear dropLive (conversion result) ((keyHashLength size).le.trans (by decide))
  obtain ⟨v, path, obs⟩ :=
    dropped.observeFrom (r := r) pc top g engine (readable (by decide)) (by decide)
      env images checks support frame item gap stackClear
  obtain ⟨before, t, box, decoded, step, rejected⟩ :=
    obs.reject (r := r) engine env images checks drop support frame stackClear
      ZeroNop.rejectLive (conversion v) (by decide)
  exact ⟨before, t, ⟨v, run.append path, box⟩, decoded, step, rejected⟩

/-- With clear flags the public Execute caller receives error 10. -/
theorem SigStep.reject (state : SigStep m i sig h a e f result)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) : VerifierRejected m result :=
  state.rejectWith ok size

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
