import BtcLean.Impl.ISA.X86.ExecuteCloneCall

/-!
  # The checked guard and frame of shallowCopyTx

  Checked claims:
  * The linked guard admits the measured frame, saving both caller
    BP and the active transaction pointer above the incoming link.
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

/-- The linked method saves BP below its return word and spills
the transaction pointer immediately above it. -/
def cloneStartMem (m : Memory) (sp bp arg : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 232) bp) (sp + 248) arg

/-- The checked stack guard admits the first two saves. The inputs,
thread, segment and zero vector remain available to the caller. -/
theorem cloneStart
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase
      btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (top : r 4 = sp + 240) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 34 ∧
      t.regs 0 = r 0 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 232 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = cloneStartMem m sp (r 5) (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 232 8 (by decide))
  x86_block saved
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
