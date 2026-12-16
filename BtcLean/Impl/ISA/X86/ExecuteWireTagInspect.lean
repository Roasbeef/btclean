import BtcLean.Impl.ISA.X86.ExecuteWireTagPrologue

/-!
  # The x86-64 non-nil encoder receiver

  Checked claims:
  * Five additional spills select the hash read with the full slice and interface pairs.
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

/-- The non-nil branch saves three slice words and two interface fields. -/
def fastSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 216) (r 3)
  let m := storeLE 8 m (sp + 208) (r 0)
  let m := storeLE 8 m (sp + 224) (r 1)
  let m := storeLE 8 m (sp + 232) (r 7)
  let m := storeLE 8 m (sp + 240) (r 6)
  m

/-- All repeated and new writes lie above the fast encoder's link. -/
theorem fastSpills_frame (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (fastSpills m sp r) (sp + 208) 40 := by
  intro x n away
  have slot (pos : Nat) (bound : pos + 8 ≤ 40) :
      DisjointRead (sp + (208 + BitVec.ofNat 64 pos)) 8 x n := by
    rw [← BitVec.add_assoc]
    exact away.storeField pos 8 bound
  erw [fastSpills, (slot 32 (by decide)).read_store, (slot 24 (by decide)).read_store,
    (slot 16 (by decide)).read_store, (slot 0 (by decide)).read_store,
    (slot 8 (by decide)).read_store]

/-- The live uint32 descriptor is nonzero. The five actual spills
retain the measured arguments leading to the hash load. -/
theorem wireTagInspect
    (mapped : Mapped btcdAMD64BinaryFastBase btcdAMD64BinaryFast m)
    (ex : UserSpan p.executable btcdAMD64BinaryFastBase btcdAMD64BinaryFast.size)
    (write : UserSpan p.writable (r 4) 264)
    (typ : r 8 = btcdAMD64Uint32TypeBase) :
    CheckedArrives p ⟨btcdAMD64BinaryFastBase + 66, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BinaryFastBase + 115 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = fastSpills m (r 4) r) := by
  have safe := missesText write ex
  x86_block mapped
  rw [ite_eq_right (by rw [typ]; decide)]
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 3) (safe.storeField 216 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 0) (safe.storeField 208 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 1) (safe.storeField 224 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 7) (safe.storeField 232 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
