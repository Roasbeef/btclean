import BtcLean.Impl.ISA.RV64.ExecuteSigningBlankAmount

/-!
  # The empty SINGLE script and back edge

  Checked claims:
  * The capacity and pointer stores bracket the disabled write barrier test.
  * The next checked output test sees the previous cursor plus one.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The zero capacity and script pointer complete this output.
The checked increment retains the selected index. -/
theorem signingBlankClear {row : Word}
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (dst : r 6 = row) (write : Span p.writable row 32) (align : row.toNat % 8 = 0)
    (safe : DisjointRead row 32 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (clear : DisjointRead row 32 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 660, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 614 ∧ t.regs 2 = r 2 ∧
      t.regs 5 = r 5 + 1 ∧ t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 (storeLE 8 m (row + 24) 0) (row + 8) 0) := by
  rv_block mapped
  simp only [dst, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have img := mapped.afterStore 8 0 (safe.storeField 24 8 (by decide))
  rv_block img
  refine ⟨barrier, ?_⟩
  erw [(clear.storeField 24 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  rv_block img
  simp only [dst, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have done := img.afterStore 8 0 (safe.storeField 8 8 (by decide))
  rv_block done 614
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The amount is the 64-bit all-ones value. Length and capacity
are cleared before the final script pointer. -/
def blankRow (m : Memory) (dst : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m dst (-1)) (dst + 16) 0) (dst + 24) 0)
    (dst + 8) 0

/-- The four stores span the 32-byte row, leaving all other reads intact. -/
theorem blankRow_frame {dst : Word} : Framed m (blankRow m dst) dst 32 := by
  unfold blankRow
  iterate 3 apply Framed.write (by decide)
  intro x n gap
  have first := gap.storeField 0 8 (by decide)
  rw [BitVec.add_zero] at first
  exact first.read_store ..

end BtcLean.Impl.ISA.RV64.Execute
