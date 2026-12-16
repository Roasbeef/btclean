import SailExecuteKeyBooleanDecision

/-!
  # The published Boolean and the returned verifier bit

  Read both address and length from the third slot before the
  pop and read the stack depth again after the pop.

  Checked claims:
  * The measured third slot encodes the comparison. The returned
    bit agrees and the main stack drops back to two items.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open NewEngine (SliceAt)
open EngineWitness.KeyHash (truePointer checkSP)

set_option maxRecDepth 65536

variable {m : Memory} {sig h : List UInt8} {signature key : Script.Token} {s u v out : State}

/-- The measured stack result is nil or a singleton one. Its
depth changes from three to two, and PopBool returns that bit. -/
def BooleanView (out u : State) (bit : Word) : Prop :=
  let slot := StackPush.slot (EngineWitness.window 2) 2
  readLE out.mem (EngineWitness.window 0 + 288 + 8) 8 = 3 ∧
  SliceAt out.mem slot (truePointer bit) (word (booleanBytes bit).length) bit ∧
  ShaReply.argument out.mem (readLE out.mem (slot + 0) 8) (readLE out.mem (slot + 8) 8) =
    booleanBytes bit ∧
  u.pc = btcdRV64AbstractVerifyBase + 54 ∧ u.regs 2 = checkSP ∧
  u.regs 10 = bit ∧ u.regs 11 = 0 ∧ u.regs 12 = 0 ∧
  readLE u.mem (EngineWitness.window 0 + 288 + 8) 8 = 2

/-- The published bytes and returned bit agree with the same
comparison result. -/
theorem BooleanRecord.view (done : BooleanRecord m sig h signature key v s out u) :
    BooleanView out u (s.regs 10) := by
  obtain ⟨slice, _, limit, _, _, _, view, _⟩ := booleanInput done.test.placed
  obtain ⟨_, pc, sp, _, value, nil, err, _⟩ := done.test.bit
  refine ⟨done.test.placed.main.2.1, slice, ?_, pc, sp, value, nil, err, done.test.main.2.1⟩
  rw [slice.1, slice.2.1]
  exact ShaReply.reads rfl (limit.trans (by decide)) view

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.BooleanRecord.view

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
