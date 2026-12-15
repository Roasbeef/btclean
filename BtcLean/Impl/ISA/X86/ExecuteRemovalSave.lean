import BtcLean.Impl.ISA.X86.ExecuteRemovalInvoke

/-!
  # The removal helper's argument saves

  Checked claims:
  * The checked guard admits the helper's frame. It saves BP,
    the signature pointer and all three program words.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The live program header and signature pointer use four slots
above removeSignature's link. The old BP is below it. -/
def savedProgram (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let old := storeLE 8 m (sp + 56) (r 5)
  let sig := storeLE 8 old (sp + 96) (r 7)
  let cap := storeLE 8 sig (sp + 88) (r 1)
  let len := storeLE 8 cap (sp + 80) (r 3)
  storeLE 8 len (sp + 72) (r 0)

/-- The linked prologue saves the program and signature pointer
without touching the return address between BP and the saved words. -/
theorem removalSave
    (mapped : Mapped btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature m)
    (ex : UserSpan p.executable btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature.size)
    (write : UserSpan p.writable sp 104)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 64).toNat)
    (top : r 4 = sp + 64) :
    CheckedArrives p ⟨btcdAMD64RemoveSignatureBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveSignatureBase + 34 ∧ t.mem = savedProgram m sp r ∧
      t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 56 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have bp := mapped.afterStore 8 (r 5) (safe.storeField 56 8 (by decide))
  x86_block bp
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have first := bp.afterStore 8 (r 7) (safe.storeField 96 8 (by decide))
  x86_block first
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have cap := first.afterStore 8 (r 1) (safe.storeField 88 8 (by decide))
  x86_block cap
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have len := cap.afterStore 8 (r 3) (safe.storeField 80 8 (by decide))
  x86_block len
  simp only [zeroAdd, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
