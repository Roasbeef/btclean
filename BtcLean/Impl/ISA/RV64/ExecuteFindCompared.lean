import BtcLean.Impl.ISA.RV64.ExecuteFindCompare

/-!
  # The RV64 comparison result and skip branch

  Checked claims:
  * A mismatch goes directly to the checked opcode reader site.
  * A match skips the measured pattern, sets the deletion bit
    and repeats the comparison before reading another opcode.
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

variable {n : Nat} {bytes : List UInt8}

variable {idx : Nat} {flag ptr : Word}

/-- The real return restores the current cursor and pattern width.
The actual low byte determines whether to skip or read an opcode. -/
theorem findCompared (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (width : readLE m (sp + 160) 8 = word n) (len : readLE m (sp + 136) 8 = 25)
    (cursor : readLE m (sp + 72) 8 = word idx) (flag : r 10 = 0 ∨ r 10 = 1) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 292, r, m⟩ (fun t =>
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m ∧ t.regs 6 = 25 ∧
      ((r 10 = 0 ∧ t.pc = btcdRV64FindAndDeleteBase + 312 ∧ t.regs 7 = word idx) ∨
       (r 10 = 1 ∧ t.pc = btcdRV64FindAndDeleteBase + 230 ∧
        t.regs 5 = word n ∧ t.regs 7 = word (idx + n) ∧ t.regs 8 = 1))) := by
  rv_block mapped
  rw [stack, width, len, cursor]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rcases flag with no | yes
  · rw [no, ite_eq_right (by decide)]
    exact ⟨_, .refl, stack, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  rw [yes, ite_eq_left (by decide)]
  rv_block mapped 230
  refine ⟨_, .refl, ?_⟩
  simp [put_apply, stack, word, BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Execute
