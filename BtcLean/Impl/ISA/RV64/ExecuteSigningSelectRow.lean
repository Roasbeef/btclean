import BtcLean.Impl.ISA.RV64.ExecuteSigningActive

/-!
  # The signing script for the selected input

  Checked claims:
  * The checked unsigned bound and barrier read guard the three stores.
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

/-- The two lengths are stored before the pointer in each copied input. -/
def signingWrite (m : Memory) (row ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (row + 48) len) (row + 56) cap) (row + 40) ptr

/-- The routine installs the saved script and increments the input cursor. -/
theorem signingSelectRow
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    {row slot : Word} (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (fit : (r 9).toNat < (readLE m (sp + 88) 8).toNat)
    (addr : readLE m (sp + 80) 8 + (r 9 <<< 3) = slot)
    (access : DataAccess p.readable slot 8) (active : readLE m slot 8 = row)
    (safe : DisjointRead row 96 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : Span p.writable row 96) (align : row.toNat % 8 = 0)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (clear : DisjointRead row 96 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 250, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 242 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧
      t.regs 9 = r 9 ∧ t.regs 10 = r 10 + 1 ∧ t.mem = signingWrite m row (r 7) (r 6) (r 8)) := by
  rv_block mapped
  rw [top, ite_eq_right (by simpa using fit)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  simp only [top, store64]
  rw [addr, active]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), access, ?_⟩
  iterate 2
    apply frameStore mapped safe write align (by decide) (by decide)
    intro mapped
    rv_block mapped
    try simp only [store64]
  refine ⟨barrier, ?_⟩
  erw [(clear.storeField 56 8 (by decide)).read_store,
    (clear.storeField 48 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  rv_block mapped
  simp only [store64]
  apply frameStore mapped safe write align (by decide) (by decide)
  intro next
  rv_block next
  rv_block next 242
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
