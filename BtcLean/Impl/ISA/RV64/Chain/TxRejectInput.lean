import BtcLean.Impl.ISA.RV64.Chain.TxReject

/-!
  # Inputs that a transaction may not have in Core on RV64

  Checked claims:
  * The rejections for equal inputs, for an input without an output and for the script of a
    coinbase record the reason.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {cell : Word}

set_option maxRecDepth 65536 in
/-- The rejection of equal inputs. -/
theorem recorded_duplicate (h : Rejecting p lib H cell .duplicate r u m) :
    Leads p lib ⟨TxFault.duplicate.base, u, m⟩
      (Reached TxFault.duplicate.tail (TxFaultKnown p lib H cell .duplicate r m)) := by
  tx_fault .duplicate 25 26 184 904

set_option maxRecDepth 65536 in
/-- The rejection of an input without an output. -/
theorem recorded_null (h : Rejecting p lib H cell .null r u m) :
    Leads p lib ⟨TxFault.null.base, u, m⟩
      (Reached TxFault.null.tail (TxFaultKnown p lib H cell .null r m)) := by
  tx_fault .null 21 22 152 1358

set_option maxRecDepth 65536 in
/-- The function reads the reason for a script of the wrong size with three loads. -/
theorem script_words (texts : Constant p coreRV64TransactionTextsBase
    coreRV64TransactionTexts m) :
    Shown p.readable 8 (10151080#64, 16) ∧ Fixed p.writable (10151080#64, 16) := by
  have size : coreRV64TransactionTexts.size = 222 := by decide
  obtain ⟨⟨shown, fixed⟩, _⟩ := texts
  rw [size] at shown fixed
  have at_ : (10151080#64 : Word) = coreRV64TransactionTextsBase + BitVec.ofNat 64 184 := by decide
  rw [at_]
  exact ⟨⟨by decide, shown_slice ⟨Nat.mod_one _, shown.read⟩ (by decide) |>.read⟩,
    fixed.part (part_slice (by decide))⟩

set_option maxRecDepth 65536 in
/-- The rejection of a coinbase script. -/
theorem recorded_script (h : Rejecting p lib H cell .script r u m) :
    Leads p lib ⟨TxFault.script.base, u, m⟩
      (Reached TxFault.script.tail (TxFaultKnown p lib H cell .script r m)) := by
  tx_open
  have start : Texts p H (txDesk .script r) 1 [] m m := .start (Since.refl.less (by decide))
  obtain ⟨source, sourceFixed⟩ := script_words texts
  clear texts
  dsimp only [TxFault.base, TxFault.tail, TxFault.text, TxFault.size, TxFault.slot,
    TxFault.mark] at *
  rv_run code' 1304
  generalize readLE m (10151092#64) 1 = v1
  generalize BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (10151088#64) 4)) = v2
  generalize readLE m (10151080#64) 8 = v3
  clear source sourceFixed
  rv_run code' 1304
  refine leads_pause (known := fun fin => Ready p H (txDesk .script r) (r 11)
    (r 2 - 152#64) (r 2 - 120#64) 1 13 m fin ∧ Host p lib cell fin ∧
    Linked p CoreBlockRV64.image fin ∧ Later p m fin)
    ⟨desk.short start fresh (by decide) (by region) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact), by assumption, by assumption,
      by assumption⟩ ?_
  rintro fin ⟨⟨⟨x, y, x1, xs, y1, ys, none, texts⟩, fresh⟩, host, code, later⟩
  have code' := code .checkTransaction
  rv_heap (desk.invalid .tx (cell := cell) texts x1 y1 ⟨by omega, by omega⟩ fresh host code
    heaps (texts.room room 2 (by decide))) with q out same keeps ⟨q10, ⟨_, short⟩, now⟩
  refine .done ⟨rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, ?_, ?_, ?_,
    by assumption, by assumption, by assumption, short, x, y, x1, y1, none, now⟩
  all_goals
    try dsimp only [TxFault.mark, TxFault.slot]
    rv_fact

end BtcLean.Impl.ISA.RV64.Chain
