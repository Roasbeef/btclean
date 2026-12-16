import SailExecuteKeyBooleanStore

/-!
  # The two unlocking items under the returned equality slice

  Keep the paired byte allocation when applicable, the actual
  store and the resulting lower slots on a single handler path.

  Checked claims:
  * Both original unlocking items and the Boolean are live at
    the linked return.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions separate)
open PushFixture (ram)
open NewEngine (Setup)
open EngineWitness.KeyHash (EqualCall EqualCode Compared truePointer EqualStored PlacedEqual)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {s v w : State}

/-- The actual branch, stack write and paired return share their
intermediate slice state. -/
def BooleanPath (s out : State) : Prop :=
  ∃ t, BooleanReady s t ∧ EqualStored s t out ∧
    PairedReturnIn ram BooleanImages t (· = out)

/-- Each measured comparison has a paired placement preserving both
original pushes and their stack headers. -/
theorem placeBoolean (seen : Compared h key v s)
    (call : EqualCall m i sig h signature key w v)
    (code : EqualCode v.mem) (setup : Setup permissions live old m) :
    ∃ out, BooleanPath s out ∧ PlacedEqual m sig h signature key v s out := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _, _, _, items, _⟩ := call
  have head := entry.2.2.header
  have held := entry.2.2.kept
  obtain ⟨t, before⟩ := booleanReady seen code
  have ready := before.1
  obtain ⟨out, stored, paired⟩ := booleanStored ready seen code (setup.after held) head
  have kept := seen.kept.trans (stored.kept ready)
  have both := stored.slots ready seen
  have main := StackPush.fields (d := 2) (slots := 1003) (ready.head seen head)
    (separate (by decide) (by decide) (by decide)) (truePointer (s.regs 10))
    (s.regs 10) (s.regs 10)
  rw [← stored.2.2.2.2.2.2] at main
  exact ⟨out, ⟨t, before, stored, paired⟩, seen, ⟨t, ready, stored⟩, kept,
    stored.links ready seen, main.1, items.1.first.keep both (by decide) (held.trans kept),
    items.1.second.keep both (by decide) (held.trans kept), main.2, stored.one ready⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.placeBoolean

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
