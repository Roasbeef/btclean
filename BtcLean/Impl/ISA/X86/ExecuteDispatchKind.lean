import BtcLean.Impl.ISA.X86.ExecuteDispatchRoute

/-!
  # The signature record tag

  Checked claims:
  * Byte zero selects the ECDSA entry sequence at +69.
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

/-- Byte zero selects the ECDSA entry sequence at +69. -/
theorem dispatchKind (mapped : Mapped btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck m)
    (ex : UserSpan p.executable btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck.size)
    (write : UserSpan p.writable sp 88)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 88).toNat)
    (top : r 4 = sp + 88)
    (read : UserSpan p.readable (r 0) 1)
    (gap : DisjointRead sp 88 (r 0) 1)
    (tag : readLE m (r 0) 1 = 0) :
    CheckedArrives p ⟨btcdAMD64VerifySigCheckBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64VerifySigCheckBase + 69 ∧ t.regs 0 = r 0 ∧ t.regs 4 = sp + 8 ∧
      t.mem = storeLE 8 m (sp + 80) (r 5) ∧
      t.regs 5 = sp + 80 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 8 (r 5) (safe.storeField 80 8 (by decide))
  x86_block a
  have add (x : Word) : x + 0 = x := BitVec.add_zero _
  simp only [zeroAdd, add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  rw [(gap.storeField 80 8 (by decide)).read_store, tag, ite_eq_left (by decide)]
  exact ⟨read, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
