import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # Arrays among the inputs of a Go function

  Compiled loops walk over an array with a pointer to the current element.
  The predicate `Rows` follows the same recursion: the array at an address is
  its first element and the array behind it.

  Checked claims:
  * `Rows.at_`: the element with an index lies at that multiple of the stride.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {α : Type} {G : Program} {S : Given} {stride : Nat} {P : Word → α → Prop}

/-- The array at `a` has one element of `stride` bytes for each entry of the
list. The elements satisfy `P`. -/
def Rows (G : Program) (S : Given) (stride : Nat) (P : Word → α → Prop) : Word → List α → Prop
  | _, [] => True
  | a, x :: xs => Shown G.p.readable 8 (a, stride) ∧ Within S.I (a, stride) ∧ P a x ∧
      Rows G S stride P (a + BitVec.ofNat 64 stride) xs

/-- An array of pointers to elements that satisfy `P`. -/
abbrev Pointers (G : Program) (S : Given) (P : Word → α → Prop) : Word → List α → Prop :=
  Rows G S 8 fun a => P (S.data a)

/-- One element of an array. -/
theorem Rows.at_ {a : Word} {xs : List α} (h : Rows G S stride P a xs) {i : Nat}
    (lt : i < xs.length) :
    Shown G.p.readable 8 (a + BitVec.ofNat 64 (stride * i), stride) ∧
      Within S.I (a + BitVec.ofNat 64 (stride * i), stride) ∧
      P (a + BitVec.ofNat 64 (stride * i)) xs[i] := by
  induction xs generalizing a i with
  | nil => cases lt
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := h
    cases i with
    | zero => simpa using ⟨shown, own, one⟩
    | succ i =>
      have := ih rest (Nat.lt_of_succ_lt_succ lt)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm stride, ← Nat.mul_succ] at this

/-- A consequence for each element. -/
theorem Rows.mono {Q : Word → α → Prop} {a : Word} {xs : List α} (h : Rows G S stride P a xs)
    (k : ∀ a, ∀ x ∈ xs, P a x → Q a x) : Rows G S stride Q a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h.1, h.2.1, k a x List.mem_cons_self h.2.2.1,
      ih h.2.2.2 fun a y mem => k a y (List.mem_cons_of_mem _ mem)⟩

end BtcLean.Impl.ISA.RV64.Go
