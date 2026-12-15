import BtcLean.Impl.ISA.RV64.ExecuteFindReserve

/-!
  # The residual length test in RV64 findAndDelete

  Checked claims:
  * The original cursor, deletion bit and remaining length are
    stored before deciding whether the pattern fits.
  * The signed comparison agrees with the bounded natural lengths.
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

/-- The scan writes the cursor, the current deletion bit and the
byte count remaining at this cursor. -/
def findTestSaved (m : Memory) (sp : Word) (idx : Nat) (flag : Word) : Memory :=
  let m := storeLE 8 m (sp + 72) (word idx)
  let m := storeLE 1 m (sp + 55) flag
  storeLE 8 m (sp + 96) (word (25 - idx))

/-- Subtraction in the register yields the exact remaining byte count. -/
theorem findRest (bound : idx ≤ 25) : (25 : Word) - word idx = word (25 - idx) := by
  have eq : (25 : Word) = word (25 - idx) + word idx := by
    rw [word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel bound]
    rfl
  rw [eq, BitVec.add_sub_cancel]

/-- The signed comparison after the three stores proceeds to the
slice checks if the pattern fits and to the next opcode otherwise. -/
theorem findTest (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (safe : DisjointRead sp 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (write : Span p.writable sp 120) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (width : r 5 = word n) (len : r 6 = 25) (cursor : r 7 = word idx)
    (bit : r 8 = flag) (bound : idx ≤ 25) (small : n ≤ 523) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 230, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + (if idx + n ≤ 25 then 252 else 312) ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = word n ∧
      t.regs 6 = 25 ∧ t.regs 7 = word idx ∧ t.mem = findTestSaved m sp idx flag) := by
  rv_block mapped
  simp only [stack, store64, cursor]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro first
  rv_block first
  simp only [stack, bit]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have second := first.afterStore 1 flag (safe.storeField 55 1 (by decide))
  rv_block second
  simp only [stack, store64, len, cursor, findRest bound]
  apply frameStore second safe write aligned (by decide) (by decide)
  intro third
  rv_block third
  rw [width, word_signed (by omega), word_signed (by omega)]
  by_cases fit : idx + n ≤ 25
  · rw [ite_eq_left (by simp; omega)]
    exact ⟨_, .refl, by rw [ite_eq_left fit]; rfl, stack, rfl, width, len, cursor, rfl⟩
  rw [ite_eq_right (by simp; omega)]
  rv_block third
  rv_block third
  exact ⟨_, .refl, by rw [ite_eq_right fit]; rfl, stack, rfl, width, len, cursor, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
