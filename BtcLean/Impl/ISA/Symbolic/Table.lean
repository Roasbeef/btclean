import BtcLean.Impl.ISA.Symbolic.IndexTree
import BtcLean.Impl.ISA.Symbolic.Result
import BtcLean.Impl.ISA.Symbolic.SearchTree

/-!
  # A table of named words

  A table and the values of the free names determine the value of every name.
  An untrusted program finds the table. Each lookup checks that the stored
  definition uses only smaller names, so a wrong table can only make a
  computation fail.

  Name 0 stands for the word 1. Its lane in a sum is the constant term.

  Checked claims:
  * The value of a defined name is the value of its definition.
  * A search returns a name with the value of the requested definition.
-/

namespace BtcLean.Impl.ISA.Symbolic

/-- The definitions of a run with a search tree for them. -/
structure Table where
  /-- Names by the key of their definition. -/
  names : SearchTree
  /-- Definitions by name. -/
  defs : IndexTree
  /-- The mask for all lanes of a sum. -/
  mask : Nat
  deriving Repr, Inhabited, Lean.ToExpr

namespace Table

/-- The stored mask covers all lanes. The masks of a computation are correct
only in this case. -/
def Ready (t : Table) : Prop := t.mask = lanes capacity

/-- The definition of a name, if it uses only smaller names. -/
def look (t : Table) (k : Nat) : Definition :=
  let d := t.defs.get k
  match Nat.blt 0 k && d.grounded k with
  | true => d
  | false => .input

/-- The value of each name for given values of the free names. -/
def value (t : Table) (free : Nat → BitVec 32) (k : Nat) : BitVec 32 :=
  match k with
  | 0 => 1
  | j + 1 => (t.look (j + 1)).value (free (j + 1)) fun i => if i < j + 1 then t.value free i else 0
termination_by k

variable {t : Table} {free : Nat → BitVec 32}

/-- Name 0 stands for the word 1. -/
theorem value_zero : t.value free 0 = 1 := by
  rw [value]

private theorem look_grounded {k : Nat} (h : t.look k ≠ .input) :
    0 < k ∧ (t.look k).grounded k = true := by
  unfold look at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i ok
    rw [Bool.and_eq_true] at ok
    exact ⟨Nat.blt_eq.mp ok.1, by simp [ok.2]⟩
  · exact absurd rfl h

/-- The value of a defined name is the value of its definition. -/
theorem value_look {k : Nat} (h : t.look k ≠ .input) (x : BitVec 32) :
    t.value free k = (t.look k).value x (t.value free) := by
  obtain ⟨pos, ok⟩ := look_grounded h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [value]
  exact Definition.value_congr (fun i lt => ite_eq_left lt) ok _ _

/-- A free name has the given value. -/
theorem value_free {k : Nat} (pos : 0 < k) (h : t.look k = .input) :
    t.value free k = free k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [value, h]
  rfl

/-- The name of a definition. -/
def intern (t : Table) (d : Definition) : Result Nat :=
  let k := t.names.find d.key
  match (t.look k).beq d with
  | true => .ok k
  | false => .miss d

/-- A search returns a name with the value of the requested definition. -/
theorem value_intern {d : Definition} {k : Nat} (h : t.intern d = .ok k) (x : BitVec 32) :
    t.value free k = d.value x (t.value free) := by
  unfold intern at h
  dsimp only at h
  split at h
  · rename_i same
    cases h
    have eq := Definition.eq_of_beq same
    rw [value_look (fun none => ?_) x, eq]
    rw [none] at same
    simp [Definition.beq] at same
  · contradiction

/-- The sum that consists of one name. -/
def unit (k : Nat) : Result Nat := match Nat.blt k capacity with
  | true => .ok (1 <<< (64 * k))
  | false => .fail 1

/-- The sum of one name has its value. -/
theorem value_unit {ρ : Nat → BitVec 32} {k n : Nat} (h : unit k = .ok n) :
    sumValue ρ n = ρ k := by
  unfold unit at h
  split at h
  · rename_i lt
    cases h
    rw [sumValue, laneSum_unit (Nat.blt_eq.mp lt), Nat.zero_add]
  · contradiction

end Table

end BtcLean.Impl.ISA.Symbolic
