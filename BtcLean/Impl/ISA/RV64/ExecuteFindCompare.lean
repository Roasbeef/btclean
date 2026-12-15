import BtcLean.Impl.ISA.RV64.ExecuteFindTest
import BtcLean.Impl.ISA.RV64.ExecuteMemEqual

/-!
  # The linked RV64 comparison inside findAndDelete

  Checked claims:
  * A fitting nonempty pattern passes the two checked slice bounds.
  * The actual linked call and trampoline pass the script at the
    current cursor, the complete pattern and the measured count.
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

/-- The arithmetic shift for a cursor strictly below the end
leaves that cursor intact as a byte offset. -/
theorem findOffset (bound : idx < 25) :
    word idx &&& (word idx - 25).sshiftRight 63 = word idx := by
  have test : ∀ i : Fin 25, word i.val &&& (word i.val - 25).sshiftRight 63 =
      word i.val := by decide +kernel
  exact test ⟨idx, bound⟩

/-- The call uses precisely the remaining program prefix and the
pointer to the original pattern read from its saved header. -/
theorem findCompare (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (jump : Mapped btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline m)
    (jumpEx : TextAccess p btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (width : r 5 = word n) (cursor : r 7 = word idx)
    (program : readLE m (sp + 128) 8 = 0x9000) (cap : readLE m (sp + 144) 8 = 25)
    (pattern : readLE m (sp + 152) 8 = ptr) (positive : 0 < n) (fit : idx + n ≤ 25) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 252, r, m⟩ (fun t =>
      t.pc = btcdRV64MemEqualBase ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 292 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0x9000 + word idx ∧
      t.regs 11 = ptr ∧ t.regs 12 = word n ∧ t.mem = m) := by
  have total : (word n + word idx).toNat = n + idx := by
    rw [word, word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offset : (word idx).toNat = idx := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_block mapped
  rw [stack, cap, cursor, width]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [total]; change ¬decide (25 < n + idx) = true; simp; omega)]
  rv_block mapped
  rw [cursor, ite_eq_right (by rw [total, offset]; simp)]
  rv_block mapped
  rw [stack, program, pattern, cursor, findOffset (by omega)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  change CheckedArrives p ⟨btcdRV64MemEqualTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, width, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
