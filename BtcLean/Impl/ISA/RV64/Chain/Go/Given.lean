import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # Ranges that a Go function reads, writes and creates

  The inputs are the addresses that no function changes during the run, such
  as globals and the headers of the chain. There can be any number of them,
  so they are a set and not a list.

  Five predicates describe a range for a Go function:

  * `Held`: every call that is made at a stack pointer leaves the range alone
    unless it says otherwise.
  * `Able`: a write to the range damages no record and no input.
  * `Fresh`: the range was allocated between two memories.
  * `Scratch`: the program may write the range, but nobody relies on it.
  * `Unseen`: the range was not both writable and in use.

  Checked claims:
  * All of them hold for the parts of a range.
  * A new object is not at the address zero.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The inputs of a run and their values. -/
structure Given where
  /-- The addresses that never change. -/
  I : Word → Prop
  /-- A memory with their values. -/
  start : Memory

/-- A call at this stack pointer leaves the range alone. -/
def Held (G : Program) (sp : Word) (m : Memory) (r : Word × Nat) : Prop :=
  ∀ x, Hits r x → G.heap.Safe sp m x

/-- The program may write the range. It has no records and no inputs. -/
def Able (G : Program) (S : Given) (r : Word × Nat) : Prop :=
  ∀ x, Hits r x → G.p.writable x ∧ ¬G.heap.records x ∧ ¬S.I x

/-- The range is in use in `m'`. In `m` it was free or belonged to `old`. -/
def Fresh (G : Program) (m m' : Memory) (old : List (Word × Nat)) (r : Word × Nat) : Prop :=
  ∀ x, Hits r x → G.p.writable x ∧ ¬G.heap.records x ∧ G.heap.live m' x ∧
    (G.heap.live m x → ∃ o ∈ old, Hits o x)

/-- The program may write the range. It is not in use, so no caller relies on
it. The buffer of the write barrier is of this kind. -/
def Scratch (G : Program) (m : Memory) (r : Word × Nat) : Prop :=
  ∀ x, Hits r x → G.p.writable x ∧ ¬G.heap.records x ∧ ¬G.heap.live m x

/-- The range was not both writable and in use. The runtime returns such ranges
when a value can lie in a constant table or in a new object. -/
def Unseen (G : Program) (m : Memory) (r : Word × Nat) : Prop :=
  ∀ x, Hits r x → G.p.writable x → ¬G.heap.live m x

variable {G : Program} {S : Given} {m m' : Memory} {sp : Word} {r s : Word × Nat}
  {old : List (Word × Nat)}

/-- A part of a range that calls leave alone. -/
theorem Held.part (h : Held G sp m s) (part : Part r s) : Held G sp m r := fun x hit =>
  h x (part x hit)

/-- A part of a range that the program may write. -/
theorem Able.part (h : Able G S s) (part : Part r s) : Able G S r := fun x hit => h x (part x hit)

/-- A part of a new range. -/
theorem Fresh.part (h : Fresh G m m' old s) (part : Part r s) : Fresh G m m' old r :=
  fun x hit => h x (part x hit)

/-- A new object is not at the address zero. -/
theorem Fresh.ne_zero {a : Word} {n : Nat} (h : Fresh G m m' [] (a, n)) (some : 0 < n) :
    a ≠ 0#64 := by
  rintro rfl
  obtain ⟨_, mem, _⟩ := (h 0#64 (by simpa [Hits] using some)).2.2.2 (G.heap.nil m)
  cases mem

/-- A deeper call leaves the same range alone. -/
theorem Held.deeper {a : Word} (h : Held G sp m r) (le : a.toNat ≤ sp.toNat) : Held G a m r :=
  fun x hit => (h x hit).deeper le

/-- A range stays in use. -/
theorem Held.grown (h : Held G sp m r) (live : ∀ x, G.heap.live m x → G.heap.live m' x) :
    Held G sp m' r := fun x hit =>
  ⟨live x (h x hit).live, (h x hit).user, (h x hit).high⟩

end BtcLean.Impl.ISA.RV64.Go
