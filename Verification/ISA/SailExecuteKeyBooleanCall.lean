import SailExecuteKeyBooleanPlace

/-!
  # The paired equality wrapper calls the Boolean verifier

  After returning through the real equality link, the wrapper
  reloads the saved engine and calls abstractVerify. Keep the
  measured opcode and error identifier at that call.

  Checked claims:
  * Both call segments reach PopBool with the actual frame and
    certified verification code.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram below)
open EngineWitness (separate writable)
open EngineWitness.KeyHash (EqualCode PlacedEqual checkSP CheckCall)
open Execute (callVerify enterVerify)
open Tokenizer (record)

set_option maxRecDepth 65536

variable {m : Memory} {sig h : List UInt8} {signature key : Script.Token} {s v out : State}

/-- The paired wrapper passes the equality opcode, engine and
error identifier to abstractVerify and enters the actual PopBool. -/
def BooleanCall (out t : State) : Prop :=
  ∃ u, Relation.ReflTransGen (PairedIn ram BooleanImages) out u ∧
    u.pc = btcdRV64AbstractVerifyBase ∧ u.regs 1 = btcdRV64OpcodeEqualVerifyBase + 68 ∧
    u.regs 10 = record btcdRV64OpcodesBase 136 ∧ u.regs 11 = EngineWitness.window 0 ∧
    u.regs 12 = 21 ∧ Relation.ReflTransGen (PairedIn ram BooleanImages) u t

/-- Publication of the Boolean reaches the actual PopBool entry
with the saved verification frame. -/
theorem verifyBoolean (done : PlacedEqual m sig h signature key v s out)
    (code : EqualCode out.mem) (guard : readLE out.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ t, BooleanCall out t ∧ CheckCall out t ∧ Loaded ram BooleanImages t.mem := by
  have loaded := booleanLoaded code
  obtain ⟨_, _, _, pc, top, thread, nil, _⟩ := done.path
  obtain ⟨u, enter, start, ra, sp, g, opcode, vm, err, mem⟩ :=
    callVerify (p := booleanPolicy) code.handler.1 (member_access .handler code.handler.2.1)
      top nil done.saved.1 done.saved.2.1
      ⟨by decide, below (by decide)⟩ ⟨by decide, below (by decide)⟩
  rw [← pc] at enter
  have next := loaded.after enter
  obtain ⟨ex, verify, _⟩ := next _ _ .verify
  obtain ⟨t, path, atPop, link, stack, tg, ptr, heap⟩ :=
    enterVerify (p := booleanPolicy) (r := u.regs) (sp := checkSP) verify
      (member_access .verify ex) (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) (by rw [sp]; decide)
      (by rw [g, thread]; exact ⟨by decide, below (by decide)⟩)
      (by rw [g, thread, mem, guard]; decide)
      (by rw [vm]; exact ⟨by decide, heapRead (by decide) (by decide)⟩)
  rw [← start] at path
  rw [vm] at ptr
  rw [mem, ra, opcode, err] at heap
  obtain ⟨checked, paired⟩ := booleanStep loaded enter (by rw [start]; decide)
  obtain ⟨call, step⟩ := booleanStep next path (by rw [atPop]; decide)
  exact ⟨t, ⟨u, paired, start, ra, opcode, vm, err, step⟩,
    ⟨⟨u, checked, start, ra, opcode, vm, err, call⟩, atPop, link,
      stack, tg.trans (g.trans thread), ptr, heap⟩, next.after path⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.verifyBoolean

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
