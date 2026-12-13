import BtcLean.Impl.ISA.RV64.ExecuteDrop
import BtcLean.Impl.ISA.RV64.EngineResult

/-!
  # The linked RV64 DropN error for count zero

  Step calls DropN with the empty alternate stack. The linked code
  builds a three-word error before Step discards it. The call passes
  through the linker trampoline.

  Checked claims:
  * DropN reaches convT with code 28, its linked message pointer and
    the message length 46.
  * After the helper returns, DropN forwards the boxed pointer and
    returns to the saved link with the error table.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra : Word}

/-- At convT the local frame holds the caller's link and the
three-word description of the nonpositive DropN argument. -/
def DropRequest (m : Memory) (sp ra g : Word) (s : State) : Prop :=
  s.pc = btcdRV64ConvTBase ∧ s.regs 1 = btcdRV64DropNBase + 82 ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = errorType btcdRV64ErrorITab ∧
  s.regs 11 = sp + 32 ∧ Framed m s.mem sp 56 ∧ readLE s.mem sp 8 = ra ∧
  Spend.ErrorAt s.mem (sp + 32) 28 0x5b0457 46

/-- The count-zero branch saves the caller link and writes error 28
before entering convT at the mapped trampoline's target. -/
theorem requestDrop (mapped : Mapped btcdRV64DropNBase btcdRV64DropN m)
    (ex : TextAccess p btcdRV64DropNBase btcdRV64DropN.size)
    (safe : DisjointRead sp 56 btcdRV64DropNBase btcdRV64DropN.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 56 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 56) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 56) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 56).toNat) (empty : r 11 = 0) :
    CheckedArrives p ⟨btcdRV64DropNBase, r, m⟩ (DropRequest m sp (r 1) (r 27)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block image
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block image
  rw [empty, ite_eq_left (by decide)]
  rv_block image
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have second := image.afterStore 8 28 (safe.storeField 32 8 (by decide))
  rv_block second
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have third := second.afterStore 8 0x5b0457 (safe.storeField 40 8 (by decide))
  rv_block third
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have last := third.afterStore 8 46 (safe.storeField 48 8 (by decide))
  rv_block last
  have frame : Framed m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) (r 1))
      (sp + 32) 28) (sp + 40) 0x5b0457) (sp + 48) 46) sp 56 :=
    Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
      (Framed.write (by decide) (fun _ _ _ => rfl))))
  have saved : readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) (r 1))
      (sp + 32) 28) (sp + 40) 0x5b0457) (sp + 48) 46) (sp + 0) 8 = r 1 := by
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  have linked := frame.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block linked
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at frame saved
  refine ⟨_, .refl, rfl, rfl, ?_, rfl, rfl, ?_, frame, saved, ?_⟩
  · simp [put_apply]
  · simp [put_apply]
  simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- On return from convT the method returns a nonnil error interface
containing the pointer from the helper and the linked error table. -/
theorem leaveDrop (mapped : Mapped btcdRV64DropNBase btcdRV64DropN m)
    (ex : TextAccess p btcdRV64DropNBase btcdRV64DropN.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DropNBase + 82, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 56 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DropNBase btcdRV64DropN.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
