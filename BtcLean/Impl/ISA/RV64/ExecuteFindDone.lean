import BtcLean.Impl.ISA.RV64.ExecuteFindEmit

/-!
  # Checking the final RV64 deletion flag

  Checked claims:
  * The saved change byte selects the unchanged return or the suffix copy.
  * With the cursor at 25, no source bytes remain and capacity suffices.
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

variable {cut len : Nat}

/-- The saved change byte selects the original header or the suffix path. -/
theorem findDone {changed : Bool}
    (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (bit : readLE m (sp + 55) 1 = if changed then 1 else 0) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 328, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + (if changed then 336 else 444) ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [stack, bit]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  cases changed <;> exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- On the changed branch the final cursor leaves no suffix.
The linked checks pass and select the saved output pointer. -/
theorem findTail (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (program : readLE m (sp + 128) 8 = 0x9000)
    (len : readLE m (sp + 136) 8 = 25) (cap : readLE m (sp + 144) 8 = 25)
    (cursor : readLE m (sp + 72) 8 = 25) (rest : readLE m (sp + 96) 8 = 0)
    (stored : readLE m (sp + 56) 8 = word n) (room : readLE m (sp + 64) 8 = 25)
    (buffer : readLE m (sp + 104) 8 = ptr) (bound : n ≤ 25) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 336, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 414 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = word n ∧ t.regs 6 = word n ∧ t.regs 7 = 25 ∧ t.regs 10 = ptr ∧
      t.regs 11 = 0x9000 ∧ t.regs 13 = 0 ∧ t.mem = m) := by
  rv_block mapped
  rw [stack, len, cursor, ite_eq_right (by decide)]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [stack, cap, program, rest, stored, room,
    show (0 : Word) + word n = word n from BitVec.zero_add _]
  iterate 5 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  have small : (word n).toNat ≤ 25 := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact bound
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  rw [stack, buffer]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl, rfl,
    stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
