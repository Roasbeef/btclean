import BtcLean.Impl.ISA.RV64.ExecutePushStore
import BtcLean.Impl.ISA.StackImages

/-!
  # The RV64 opcode handler checks the main stack capacity

  Checked claims:
  * The checked capacity branch follows the saved engine pointer
    and selects the in-place store for any non-full array.
  * Its operands are the actual array, the next depth and the
    allocated digest pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra : Word} {s : State}



variable {vm main : Word} {d slots : Nat}

/-- Recovering the receiver and the three stack words takes the
in-place branch when the incremented depth fits the allocation. -/
theorem hashRoom (mapped : Mapped btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 m)
    (ex : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (top : r 2 = sp) (slot : DataAccess p.readable (sp + 152) 8)
    (receiver : readLE m (sp + 152) 8 = vm)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (head : SliceAt m (vm + 288) main (word d) (word slots))
    (room : d < slots) (fit : slots < 2 ^ 64) :
    CheckedArrives p ⟨btcdRV64OpcodeHash160Base + 260, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeHash160Base + 338 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.regs 6 = r 6 ∧ t.regs 10 = main ∧ t.regs 11 = word (d + 1) ∧
      t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using head.2.1
  have cap : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using head.2.2
  rv_block mapped
  rw [top, receiver, depth, data, cap]
  refine ⟨slot, Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  have fresh : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  rw [fresh]
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt
    (show d + 1 < 2 ^ 64 by omega)]
  rw [ite_eq_left (decide_eq_true (show d + 1 ≤ slots by omega))]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
