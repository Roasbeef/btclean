import BtcLean.Impl.ISA.RV64.ExecuteSigningBlankTest

/-!
  # The amount of an earlier SINGLE output

  Checked claims:
  * The linked caller reads the current slot, writes minus one to the amount,
    and checks the length and slot a second time.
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

/-- The first measured slot provides the eight-byte amount store.
The scaled cursor remains available for the script edit. -/
theorem signingBlankAmount
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    {row slot : Word} (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (fit : (r 5).toNat < (readLE m (sp + 112) 8).toNat)
    (addr : readLE m (sp + 104) 8 + (r 5 <<< 3) = slot)
    (access : DataAccess p.readable slot 8) (active : readLE m slot 8 = row)
    (write : Span p.writable row 32) (align : row.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 618, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 642 ∧ t.regs 2 = sp ∧
      t.regs 5 = r 5 ∧ t.regs 7 = r 5 <<< 3 ∧ t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 m row (-1)) := by
  rv_block mapped
  simp only [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using fit)]
  rv_block mapped
  simp only [top, store64]
  rw [addr, active]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), access,
    ⟨align, by simpa using write.field 0 8 (by decide)⟩, _, .refl,
    rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- The second read of the slot precedes the store to the script length. -/
theorem signingBlankLength
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    {row slot : Word} (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (fit : (r 5).toNat < (readLE m (sp + 112) 8).toNat)
    (addr : readLE m (sp + 104) 8 + (r 5 <<< 3) = slot)
    (access : DataAccess p.readable slot 8) (active : readLE m slot 8 = row)
    (write : Span p.writable row 32) (align : row.toNat % 8 = 0)
    (scaled : r 7 = r 5 <<< 3) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 642, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 660 ∧ t.regs 2 = sp ∧
      t.regs 5 = r 5 ∧ t.regs 6 = row ∧ t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 m (row + 16) 0) := by
  rv_block mapped
  simp only [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using fit)]
  rv_block mapped
  simp only [top, store64]
  rw [scaled, addr, active]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), access,
    Spend.rvSlot write align (by decide) (by decide) (by decide), _, .refl,
    rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
