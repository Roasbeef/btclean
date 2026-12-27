import BtcLean.Impl.ISA.RV64.Chain.Objects.Given

/-!
  # Records in a row

  A walk over a vector goes from record to record. `Steady` names the
  predicates that survive changes of writable bytes. The records of
  Core have it as an instance of `Fact`.

  Checked claims:
  * `Rows.frozen`: the records survive changes of writable bytes.
  * `more_rows`, `some_rows`: a walk over the records reaches the end only
    behind the last record.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word} {n step : Nat} {α : Type}
  {row : Word → α → Memory → Prop} {xs : List α}

/-- A predicate that survives changes of writable bytes. -/
def Steady (p : Permissions) (row : Word → α → Memory → Prop) : Prop :=
  ∀ {a : Word} {x : α} {m heap : Memory}, row a x m → Frozen p m heap → row a x heap

/-- Records of `step` bytes in a row. -/
def Rows (p : Permissions) (row : Word → α → Memory → Prop) (step : Nat) :
    Word → List α → Memory → Prop
  | _, [], _ => True
  | a, x :: xs, m => row a x m ∧ Rows p row step (a + BitVec.ofNat 64 step) xs m

/-- Records survive changes of writable bytes. -/
theorem Rows.frozen [steady : Fact (Steady p row)] (h : Rows p row step a xs m)
    (keep : Frozen p m heap) : Rows p row step a xs heap := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨steady.out h.1 keep, ih h.2⟩

/-- Behind the first of several records the end is not reached. -/
theorem more_rows (pos : 0 < step) (room : a.toNat + step * (n + 2) < 2 ^ 63) :
    a + BitVec.ofNat 64 (step * (n + 2)) ≠ a + BitVec.ofNat 64 step := by
  intro eq
  have eq := congrArg BitVec.toNat eq
  have : step * (n + 2) = step * n + step + step := by rw [Nat.mul_add]; omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  rw [Nat.mod_eq_of_lt (by omega : step * (n + 2) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : step < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at eq
  omega

/-- In front of a record the end is not reached. -/
theorem some_rows (pos : 0 < step) (room : a.toNat + step * (n + 1) < 2 ^ 63) :
    a + BitVec.ofNat 64 (step * (n + 1)) ≠ a := by
  intro eq
  have eq := congrArg BitVec.toNat eq
  rw [Nat.mul_succ] at room eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  omega

/-- The end of the remaining records. -/
theorem next_rows : a + BitVec.ofNat 64 (step * (n + 1)) =
    a + (BitVec.ofNat 64 step + BitVec.ofNat 64 (step * n)) := by
  rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

/-- The remaining records fit. -/
theorem next_room (room : a.toNat + step * (n + 1) < 2 ^ 63) :
    (a + BitVec.ofNat 64 step).toNat + step * n < 2 ^ 63 := by
  rw [Nat.mul_succ] at room
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Chain
