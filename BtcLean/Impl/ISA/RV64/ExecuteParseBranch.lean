import BtcLean.Impl.ISA.RV64.ExecutePolicyLinks

/-!
  # The RV64 key parse result and signature call

  Checked claims:
  * The low-byte test selects either the key failure block or the
    signature parser with its actual pointer, reduced length and capacity.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- A zero key result selects the error block. Otherwise the three
saved signature words become the arguments of the linked parser call. Only
the low byte of the result register counts. -/
theorem branchKeyWith
    (mapped : Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (top : r 2 = sp) (ok : Bool) (bit : r 10 &&& 0xff = if ok then 1 else 0)
    (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigAndPubkeyBase + 252, r, m⟩ (fun t =>
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      if ok then
        t.pc = btcdRV64ECDSASignatureParsesBase ∧
        t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 270 ∧
        t.regs 10 = readLE m (sp + 112) 8 ∧
        t.regs 11 = readLE m (sp + 48) 8 ∧
        t.regs 12 = readLE m (sp + 128) 8
      else t.pc = btcdRV64ParseBaseSigAndPubkeyBase + 320) := by
  rv_block mapped
  rw [bit]
  cases ok
  · rw [ite_eq_left (by decide)]
    exact ⟨_, .refl, top, rfl, rfl, rfl⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [top]
  refine ⟨?_, ?_, ?_, _, .refl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

/-- The same when the whole result register holds the result. -/
theorem branchKey
    (mapped : Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (top : r 2 = sp) (ok : Bool) (bit : r 10 = if ok then 1 else 0)
    (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigAndPubkeyBase + 252, r, m⟩ (fun t =>
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      if ok then
        t.pc = btcdRV64ECDSASignatureParsesBase ∧
        t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 270 ∧
        t.regs 10 = readLE m (sp + 112) 8 ∧
        t.regs 11 = readLE m (sp + 48) 8 ∧
        t.regs 12 = readLE m (sp + 128) 8
      else t.pc = btcdRV64ParseBaseSigAndPubkeyBase + 320) :=
  branchKeyWith mapped ex top ok (by rw [bit]; cases ok <;> decide) read aligned

end BtcLean.Impl.ISA.RV64.Execute
