import BtcLean.Impl.ISA.RV64.WideRounds

/-!
  # Loops that copy an array in Go code on RV64

  The proof of one round gives a fact about the whole loop.

  Checked claims:
  * `leads_duplicate`: after the rounds the bytes at the destination are those
    of the source.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE)
open BtcLean.Impl.ISA.Core.Sha (byte_read)
open BtcLean.Impl.ISA.Symbolic

variable {p : Permissions} {lib : Library} {m : Memory} {u : Nat → Word} {n : Nat}

/-- The state after `k` rounds of a loop that copies the bytes at `b` to `a`.
The register `d` has the address of the next destination, `s` that of the next
source. The register `w` has the last byte. -/
structure Duplicating (p : Permissions) (m : Memory) (u : Nat → Word) (w d s : Nat) (a b : Word)
    (k : Nat) (q : Nat → Word) (heap : Memory) : Prop where
  /-- Only the pointers and the scratch register change. -/
  regs : ∃ x, q = put (put (put u w x) d (a + BitVec.ofNat 64 (8 * k))) s
    (b + BitVec.ofNat 64 (8 * k))
  /-- Only the destination changes. -/
  changes : Changes [(a, 8 * k)] m heap
  /-- The bytes are those of the source. -/
  same : ∀ j < 8 * k, heap (a + BitVec.ofNat 64 j) = m (b + BitVec.ofNat 64 j)
  /-- The program stays in place. -/
  frozen : Frozen p m heap

/-- One round of a loop that copies the bytes at `y` to `x`. -/
def Duplicated (m : Memory) (x y : Word) (heap : Memory) : Prop :=
  Changes [(x, 8)] m heap ∧
    ∀ j < 8, readLE heap (x + BitVec.ofNat 64 j) 1 = readLE m (y + BitVec.ofNat 64 j) 1

/-- A loop that copies an array. -/
theorem leads_duplicate {head exit a b : Word} {w d s : Nat} (target : u d = a) (source : u s = b)
    (small : 8 * n < 2 ^ 64) (some : 0 < n) (gap : Apart (a, 8 * n) (b, 8 * n))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (round : ∀ i < n, ∀ x heap, Frozen p m heap →
      Leads p lib ⟨head, put (put (put u w x) d (a + BitVec.ofNat 64 (8 * i))) s
        (b + BitVec.ofNat 64 (8 * i)), heap⟩ fun t =>
        t.pc = (if i + 1 = n then exit else head) ∧
          (∃ x, t.regs = put (put (put u w x) d (a + BitVec.ofNat 64 (8 * (i + 1)))) s
            (b + BitVec.ofNat 64 (8 * (i + 1)))) ∧
          Duplicated heap (a + BitVec.ofNat 64 (8 * i)) (b + BitVec.ofNat 64 (8 * i)) t.mem) :
    Leads p lib ⟨head, u, m⟩ fun t =>
      t.pc = exit ∧ Duplicating p m u w d s a b n t.regs t.mem := by
  have main : ∀ k < n, Leads p lib ⟨head, u, m⟩ fun t =>
      t.pc = (if k + 1 = n then exit else head) ∧
        Duplicating p m u w d s a b (k + 1) t.regs t.mem := by
    intro k
    induction k with
    | zero =>
      intro lt
      have first := (round 0 lt (u w) m .refl).frozen keep
      rw [Nat.mul_zero, BitVec.add_zero, BitVec.add_zero, put_own rfl, put_own target,
        put_own source] at first
      refine first.mono fun t ⟨⟨at_, regs, done⟩, same⟩ => ⟨at_, regs, done.1, ?_, same⟩
      intro j lt
      rw [byte_read t.mem, done.2 j lt, ← byte_read]
    | succ k ih =>
      intro lt
      refine (ih (by omega)).bind fun ⟨pc, q, heap⟩ ⟨at_, old⟩ => ?_
      dsimp only at at_ old
      rw [ite_eq_right (by omega)] at at_
      obtain ⟨⟨x, rfl⟩, changes, zero, frozen⟩ := old
      subst at_
      refine ((round _ lt x heap frozen).frozen keep).mono fun t ⟨⟨at_, regs, done⟩, same⟩ =>
        ⟨at_, regs, next_changes (by omega) changes done.1, fun j lt => ?_,
          frozen.trans same⟩
      by_cases old : j < 8 * (k + 1)
      · rw [next_old (by omega) done.1 old]
        exact zero j old
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
        rw [← next_offset, byte_read t.mem, done.2 i (by omega), ← byte_read, next_offset]
        refine changes _ (List.forall_mem_singleton.mpr (Nat.le_of_not_lt fun hit => ?_))
        exact gap _ (Nat.lt_trans hit (by dsimp only; omega)) (hits_offset (by omega))
  have last := main (n - 1) (by omega)
  rw [Nat.sub_add_cancel some, ite_eq_left rfl] at last
  exact last

end BtcLean.Impl.ISA.RV64.Wide
