import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.X86.ExecuteDispatchFill

/-!
  # The nil signature cache

  Checked claims:
  * The empty cache reaches the method selector at +38.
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

/-- The empty cache reaches the method selector at +38. -/
theorem dispatchRoute (mapped : Mapped btcdAMD64CheckSignatureBase btcdAMD64CheckSignature m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureBase btcdAMD64CheckSignature.size)
    (write : UserSpan p.writable sp 32)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 32).toNat)
    (top : r 4 = sp + 32) (nil : r 0 = 0) :
    CheckedArrives p ⟨btcdAMD64CheckSignatureBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64VerifySigCheckBase ∧ t.regs 0 = r 3 ∧ t.regs 4 = sp ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 24) (r 5)) sp (btcdAMD64CheckSignatureBase + 38) ∧
      t.regs 5 = sp + 24 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 8 (r 5) (safe.storeField 24 8 (by decide))
  x86_block a
  rw [nil, ite_eq_left (by decide)]
  x86_block a
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
