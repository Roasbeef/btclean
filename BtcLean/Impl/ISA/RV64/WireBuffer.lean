import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.ExecuteSerializerSlice
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The buffer choice of btcd's RV64 serializer

  BtcEncode tests the result of the receive. It uses the received slice, or it
  asks the allocator for eight bytes.

  Checked claims:
  * After a hit the code installs the received buffer.
  * After a miss the code calls makeslice for eight bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp b : Word}

/-- A received buffer goes through the bounds check and into the slice. -/
theorem serializerHit (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (safe : DisjointRead sp 160 btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (write : Span p.writable sp 160) (read : Span p.readable sp 160) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (hit : r 10 &&& 255 ≠ 0) (ptr : readLE m (sp + 128) 8 = b)
    (cap : readLE m (sp + 144) 8 = 8) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 92, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBase + 142 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = b ∧ t.regs 6 = 8 ∧ t.regs 16 = 8 ∧ t.mem = serializerSlice m sp b) := by
  rv_block mapped
  rw [ite_eq_right (by simpa using hit)]
  rv_block mapped
  simp only [top, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ptr, cap]
  rv_block mapped
  simp only [BitVec.reduceAdd]
  iterate 3
    rv_block mapped
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- After an empty receive the code calls the allocator through a trampoline. -/
theorem serializerMiss (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size) (miss : r 10 &&& 255 = 0)
    (jump : Mapped btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline m)
    (jumpEx : TextAccess p btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 92, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceBase ∧ t.regs 1 = btcdRV64TxEncodeBase + 124 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ByteTypeBase ∧
      t.regs 11 = 8 ∧ t.regs 12 = 8 ∧ t.mem = m) := by
  rv_block mapped
  rw [miss, ite_eq_left (by decide)]
  rv_block mapped
  rv_block jump
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
