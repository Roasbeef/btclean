import BtcLean.Impl.ISA.RV64.WideRounds

/-!
  # Loops that clear an array in Go code on RV64

  The proof of one round gives a fact about the whole loop.

  Checked claims:
  * `leads_clear`: after the rounds all bytes of the array are zero.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE)
open BtcLean.Impl.ISA.Core.Sha (byte_read)
open BtcLean.Impl.ISA.Symbolic

variable {p : Permissions} {lib : Library} {m : Memory} {u : Nat → Word} {n : Nat}

/-- The state after `k` rounds of a loop that clears the bytes at `a`. The
register `d` has the address of the next byte. -/
structure Clearing (p : Permissions) (m : Memory) (u : Nat → Word) (d : Nat) (a : Word) (k : Nat)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- Only the pointer changes. -/
  regs : q = put u d (a + BitVec.ofNat 64 (8 * k))
  /-- Only these bytes change. -/
  changes : Changes [(a, 8 * k)] m heap
  /-- The bytes are zero. -/
  zero : ∀ j < 8 * k, heap (a + BitVec.ofNat 64 j) = 0
  /-- The program stays in place. -/
  frozen : Frozen p m heap

/-- One round of a loop that clears the bytes at `x`. -/
def Cleared (m : Memory) (x : Word) (heap : Memory) : Prop :=
  Changes [(x, 8)] m heap ∧ ∀ j < 8, readLE heap (x + BitVec.ofNat 64 j) 1 = 0#64

/-- A loop that clears an array. -/
theorem leads_clear {head exit a : Word} {d : Nat} (start : u d = a) (small : 8 * n < 2 ^ 64)
    (some : 0 < n) (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (round : ∀ i < n, ∀ heap, Frozen p m heap →
      Leads p lib ⟨head, put u d (a + BitVec.ofNat 64 (8 * i)), heap⟩ fun t =>
        t.pc = (if i + 1 = n then exit else head) ∧
          t.regs = put u d (a + BitVec.ofNat 64 (8 * (i + 1))) ∧
          Cleared heap (a + BitVec.ofNat 64 (8 * i)) t.mem) :
    Leads p lib ⟨head, u, m⟩ fun t => t.pc = exit ∧ Clearing p m u d a n t.regs t.mem := by
  have main : ∀ k < n, Leads p lib ⟨head, u, m⟩ fun t =>
      t.pc = (if k + 1 = n then exit else head) ∧ Clearing p m u d a (k + 1) t.regs t.mem := by
    intro k
    induction k with
    | zero =>
      intro lt
      have first := (round 0 lt m .refl).frozen keep
      rw [Nat.mul_zero, BitVec.add_zero, put_own start] at first
      refine first.mono fun t ⟨⟨at_, regs, done⟩, same⟩ => ⟨at_, regs, done.1, ?_, same⟩
      intro j lt
      rw [byte_read t.mem, done.2 j lt]
      rfl
    | succ k ih =>
      intro lt
      refine (ih (by omega)).bind fun ⟨pc, q, heap⟩ ⟨at_, old⟩ => ?_
      dsimp only at at_ old
      rw [ite_eq_right (by omega)] at at_
      obtain ⟨rfl, changes, zero, frozen⟩ := old
      subst at_
      refine ((round _ lt heap frozen).frozen keep).mono fun t ⟨⟨at_, regs, done⟩, same⟩ =>
        ⟨at_, regs, next_changes (by omega) changes done.1, fun j lt => ?_,
          frozen.trans same⟩
      by_cases old : j < 8 * (k + 1)
      · rw [next_old (by omega) done.1 old]
        exact zero j old
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
        rw [← next_offset, byte_read t.mem, done.2 i (by omega)]
        rfl
  have last := main (n - 1) (by omega)
  rw [Nat.sub_add_cancel some, ite_eq_left rfl] at last
  exact last

end BtcLean.Impl.ISA.RV64.Wide
