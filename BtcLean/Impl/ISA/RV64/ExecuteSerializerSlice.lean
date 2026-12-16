import BtcLean.Impl.ISA.RV64.ExecuteSerializerAllocate

/-!
  # The RV64 encoder installs its allocated buffer

  Checked claims:
  * The length bound permits the actual three header stores.
  * The returned pointer and both eight-byte counts stay in their registers.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The live scratch slice occupies the three words at +128. -/
def serializerSlice (m : Memory) (sp ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 128) ptr) (sp + 136) 8) (sp + 144) 8

/-- The real capacity check and three stores retain the allocated
address in x5, with length in x16 and capacity in x6. -/
theorem serializerInstall
    (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (safe : DisjointRead sp 160 btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (write : Span p.writable sp 160) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 124, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBase + 142 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 10 ∧ t.regs 6 = 8 ∧ t.regs 16 = 8 ∧
      t.mem = serializerSlice m sp (r 10)) := by
  rv_block mapped
  simp only [BitVec.reduceAdd]
  iterate 3
    rv_block mapped
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- The slice installation leaves all reads disjoint from the local
24-byte destination unchanged. -/
theorem serializerSlice_frame {ptr : Word} :
    Scan.Framed m (serializerSlice m sp ptr) (sp + 128) 24 := by
  intro a n gap
  have z := gap.storeField 0 8 (by decide)
  have y := gap.storeField 8 8 (by decide)
  have x := gap.storeField 16 8 (by decide)
  rw [BitVec.add_assoc] at z y x
  erw [serializerSlice, x.read_store, y.read_store, z.read_store]

end BtcLean.Impl.ISA.RV64.Execute
