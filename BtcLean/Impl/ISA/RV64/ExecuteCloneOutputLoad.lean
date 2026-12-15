import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop

/-!
  # Loading the selected output

  Checked claims:
  * The four original words are loaded before any output fields change.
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

variable {src dst : Word}
/-- The load group installs the amount and retains the other three words
for the pending output header stores. -/
theorem cloneOutputLoad (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (read : Span p.readable src 32) (write : Span p.writable dst 32)
    (a : src.toNat % 8 = 0) (b : dst.toNat % 8 = 0)
    (fromPtr : r 9 = src) (toPtr : r 8 <<< 5 + r 10 = dst) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 518, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 542 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧
      t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧ t.regs 10 = r 10 ∧ t.regs 18 = dst ∧
      t.regs 9 = readLE m (src + 8) 8 ∧ t.regs 20 = readLE m (src + 16) 8 ∧
      t.regs 21 = readLE m (src + 24) 8 ∧
      t.mem = storeLE 8 m dst (readLE m src 8)) := by
  rv_block mapped
  rw [fromPtr, toPtr]
  exact ⟨⟨a, by simpa using read.field 0 8 (by decide)⟩,
    Spend.rvSlot read a (by decide) (by decide) (by decide),
    Spend.rvSlot read a (by decide) (by decide) (by decide),
    Spend.rvSlot read a (by decide) (by decide) (by decide),
    ⟨b, by simpa using write.field 0 8 (by decide)⟩,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
