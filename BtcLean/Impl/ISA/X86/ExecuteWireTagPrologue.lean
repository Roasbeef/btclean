import BtcLean.Impl.ISA.X86.ExecuteWireTagFast

/-!
  # The x86-64 fast encoder frame

  Checked claims:
  * The first six distinct saves do not touch the +177 continuation.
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

/-- The fast value encoder saves BP and five incoming arguments. -/
def fastSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 192) (r 5)
  let m := storeLE 8 m (sp + 208) (r 0)
  let m := storeLE 8 m (sp + 232) (r 7)
  let m := storeLE 8 m (sp + 240) (r 6)
  let m := storeLE 8 m (sp + 248) (r 8)
  let m := storeLE 8 m (sp + 256) (r 9)
  m

/-- All saves lie within the fast encoder and caller argument area. -/
theorem fastSaved_frame (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (fastSaved m sp r) sp 264 := by
  unfold fastSaved
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The adjusted stack check allows the six stores. The arguments
remain live in their original registers through the first type test. -/
theorem wireTagPrologue
    (mapped : Mapped btcdAMD64BinaryFastBase btcdAMD64BinaryFast m)
    (ex : UserSpan p.executable btcdAMD64BinaryFastBase btcdAMD64BinaryFast.size)
    (write : UserSpan p.writable sp 264)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 128).toNat)
    (top : r 4 = sp + 200) :
    CheckedArrives p ⟨btcdAMD64BinaryFastBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BinaryFastBase + 66 ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 192 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧
      t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.mem = fastSaved m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 5) (safe.storeField 192 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 0) (safe.storeField 208 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 7) (safe.storeField 232 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 6) (safe.storeField 240 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 8) (safe.storeField 248 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
