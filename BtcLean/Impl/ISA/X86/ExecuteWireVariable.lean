import BtcLean.Impl.ISA.X86.ExecuteWireScriptCall

/-!
  # The x86-64 variable helper frame

  Checked claims:
  * The stack guard and measured spills preserve the actual return word.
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

/-- The variable helper saves its frame pointer and live arguments. -/
def sliceSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 56) (r 5)
  let m := storeLE 8 m (sp + 120) (r 9)
  let m := storeLE 8 m (sp + 112) (r 8)
  let m := storeLE 8 m (sp + 104) (r 6)
  let m := storeLE 8 m (sp + 96) (r 7)
  let m := storeLE 8 m (sp + 80) (r 3)
  let m := storeLE 8 m (sp + 72) (r 0)
  m

/-- Every saved word lies within the occupied variable stack interval. -/
theorem sliceSaved_frame (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (sliceSaved m sp r) sp 128 := by
  unfold sliceSaved
  iterate 7 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The linked guard allows the 64-byte frame. All argument spills and
the saved BP remain separate from the return word at offset 64. -/
theorem wireVariableStart
    (mapped : Mapped btcdAMD64WriteVarBytesBufBase btcdAMD64WriteVarBytesBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteVarBytesBufBase btcdAMD64WriteVarBytesBuf.size)
    (write : UserSpan p.writable sp 128)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 64).toNat)
    (top : r 4 = sp + 64) :
    CheckedArrives p ⟨btcdAMD64WriteVarBytesBufBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteVarBytesBufBase + 44 ∧
      t.regs = put (put (put r 4 (sp + 56)) 5 (sp + 56)) 4 sp ∧ t.fsBase = fs ∧
      t.mem = sliceSaved m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 5) (safe.storeField 56 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 9) (safe.storeField 120 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 8) (safe.storeField 112 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 6) (safe.storeField 104 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 7) (safe.storeField 96 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 3) (safe.storeField 80 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
