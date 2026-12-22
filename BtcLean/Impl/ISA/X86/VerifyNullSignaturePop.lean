import BtcLean.Impl.ISA.X86.EvalCheckerPopSignature

/-!
  # Skipping the null signature after the key release

  The checked branch at the second pop observes a null first pointer.
  It publishes the empty stack end and skips the sized-delete call.

  Checked claims:
  * The saved stack address and live interpreter registers survive.
  * The only new write is the active stack's occupied end.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs array stack : Word}

/-- A null first pointer shortens the stack to zero items and
jumps directly to the false-byte test at EvalScript +13834. -/
theorem popNullSignature (mapped : Mapped base signatureCode m)
    (ex : UserSpan p.executable base signatureCode.size)
    (site : base = coreAMD64EvalScriptBase + 13778)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (saved : r 3 = stack)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 24#64) (array + 96#64))
    (empty : readLE m array 8 = 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalScriptBase + 13834 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = array ∧ t.mem = storeLE 8 m (stack + 8#64) array) := by
  x86_block mapped
  simp only [saved, zeroAdd, addZero]
  have first : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨read.field 8 8 (by decide), first, ?_⟩
  rw [head.1, head.2.1, ite_eq_right (by simp)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  simp only [BitVec.add_zero]
  refine ⟨Spend.xSlot frame (by decide), show UserSpan p.readable array 8 from
    by simpa using slots.field 0 8 (by decide),
    write.field 8 8 (by decide), ?_⟩
  erw [empty]
  have kept := Eval.mapStore (v := array) mapped ex (write.field 8 8 (by decide))
  x86_block kept
  subst base
  exact ⟨show (coreAMD64EvalScriptBase + 13834).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, top, bp, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
