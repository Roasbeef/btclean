import BtcLean.Impl.ISA.X86.ExecuteWireTagReturn
import BtcLean.Impl.ISA.X86.BinaryDispatch

/-!
  # The x86-64 binary writer frame

  Checked claims:
  * The guard and seven saves retain both interface pairs and the incoming return word.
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

/-- The binary writer saves BP and both argument pairs above its locals. -/
def tagSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 200) (r 5)
  let m := storeLE 8 m (sp + 232) (r 1)
  let m := storeLE 8 m (sp + 216) (r 0)
  let m := storeLE 8 m (sp + 224) (r 3)
  let m := storeLE 8 m (sp + 256) (r 8)
  let m := storeLE 8 m (sp + 248) (r 6)
  let m := storeLE 8 m (sp + 240) (r 7)
  m

/-- The seven saves stay within the locals and incoming argument area. -/
theorem tagSaved_frame (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (tagSaved m sp r) sp 264 := by
  unfold tagSaved
  iterate 7 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The successful check at the adjusted stack address allows seven
stores before the size calculation. -/
theorem wireTagSave
    (mapped : Mapped btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite m)
    (ex : UserSpan p.executable btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite.size)
    (write : UserSpan p.writable sp 264)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 128).toNat)
    (top : r 4 = sp + 208) :
    CheckedArrives p ⟨btcdAMD64BinaryWriteBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BinaryWriteBase + 74 ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 200 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧
      t.mem = tagSaved m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 5) (safe.storeField 200 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 1) (safe.storeField 232 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 0) (safe.storeField 216 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 3) (safe.storeField 224 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 8) (safe.storeField 256 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 6) (safe.storeField 248 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
