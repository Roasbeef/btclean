import BtcLean.Impl.ISA.RV64.ExecuteWireTagPrologue

/-!
  # The remaining RV64 fast encoder stores

  Checked claims:
  * A nonzero type leads to the length and capacity spills before the type load.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The remaining stores include three repeated interface words. -/
def fastSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 208) (r 12)
  let m := storeLE 8 m (sp + 200) (r 11)
  let m := storeLE 8 m (sp + 192) (r 10)
  let m := storeLE 8 m (sp + 224) (r 14)
  storeLE 8 m (sp + 216) (r 13)

/-- These five stores stay strictly within the caller argument words. -/
theorem fastSpills_frame : Scan.Framed m (fastSpills m sp r) (sp + 192) 40 := by
  intro x n gap
  have slot (pos : Nat) (bound : pos + 8 ≤ 40) :
      DisjointRead (sp + (192 + BitVec.ofNat 64 pos)) 8 x n := by
    rw [← BitVec.add_assoc]
    exact gap.storeField pos 8 bound
  erw [fastSpills, (slot 24 (by decide)).read_store, (slot 32 (by decide)).read_store,
    (slot 0 (by decide)).read_store, (slot 8 (by decide)).read_store,
    (slot 16 (by decide)).read_store]

/-- The UInt32 descriptor is nonzero, so the five measured spills
precede the actual hash test with all arguments still available. -/
theorem wireTagInspect
    (mapped : Mapped btcdRV64BinaryFastBase btcdRV64BinaryFast m)
    (ex : TextAccess p btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (safe : DisjointRead sp 248 btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (typ : r 15 = btcdRV64Uint32TypeBase) :
    CheckedArrives p ⟨btcdRV64BinaryFastBase + 68, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryFastBase + 82 ∧ t.regs = r ∧ t.mem = fastSpills m sp r) := by
  rv_block mapped
  rw [ite_eq_right (by rw [typ]; decide)]
  iterate 5
    rv_block mapped
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  exact ⟨_, .refl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
