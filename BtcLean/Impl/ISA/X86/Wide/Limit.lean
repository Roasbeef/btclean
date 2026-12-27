import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.X86.Limit
import BtcLean.Impl.ISA.X86.Wide.Stretch

/-!
  # Runs of the wide x86-64 machine with fewer permissions

  A run that may only store to some ranges changes only those ranges.

  Checked claims:

  * a run with fewer writable bytes is also a run with all permissions
  * the bytes outside the ranges keep their values
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)

/-- The byte lies in one of the ranges. -/
def Within (rs : List (Word × Nat)) (x : Word) : Prop := ∃ r ∈ rs, (x - r.1).toNat < r.2

variable {p : Permissions} {part : Word → Prop} {lib : Library} {post : State → Prop}
  {s t : State} {rs : List (Word × Nat)} {m heap : Memory}

private theorem span {a : Word} {n : Nat} (h : Span (writes (p.limit part)) a n) :
    Span (writes p) a n :=
  ⟨h.1, fun i lt => ⟨(h.2 i lt).1, (h.2 i lt).2.1⟩⟩

private theorem operand {a : Operand} {n : Nat} (h : Reaches (writes (p.limit part)) s n a) :
    Reaches (writes p) s n a := by
  cases a <;> first | trivial | exact span h

private theorem both {a : Operand} {b : Bool} (h : Vector (writes (p.limit part)) s b a) :
    Vector (writes p) s b a := by
  cases a <;> first
    | trivial
    | cases b
      · exact span h
      · exact ⟨h.1, span h.2⟩

/-- A step with fewer permissions is a step with all permissions. -/
theorem Step.unlimited (h : Step (p.limit part) s t) : Step p s t := by
  rcases h with h | ⟨op, n, fetched, pos, short, code, allowed, next⟩
  · exact .inl h.unlimited
  · refine .inr ⟨op, n, fetched, pos, short, code, ?_, next⟩
    cases op
    case alu op n d a =>
      cases op
      case cmp => exact allowed
      all_goals exact ⟨⟨allowed.1.1, operand allowed.1.2⟩, allowed.2⟩
    all_goals first
      | exact allowed
      | exact span allowed
      | exact operand allowed
      | exact ⟨allowed.1, span allowed.2⟩
      | exact ⟨allowed.1, operand allowed.2⟩
      | exact ⟨allowed.1, both allowed.2⟩

/-- A run with fewer writable bytes is also a run with all permissions. -/
theorem Leads.unlimited (h : Leads (p.limit part) lib s post) : Leads p lib s post :=
  ISA.Served.allow h fun _ _ => Step.unlimited

/-- Only the bytes in the ranges can differ after a run that may store there alone. -/
theorem changes_of_frozen (h : Frozen (user (p.limit (Within rs))) m heap) :
    Changes rs m heap :=
  fun x out => h x fun ⟨_, _, r, mem, lt⟩ => absurd lt (Nat.not_lt.mpr (out r mem))

/-- Stores to a part of one of the ranges are allowed. -/
theorem span_within {a base : Word} {n size off : Nat} (h : Span (writes p) base size)
    (mem : (base, size) ∈ rs) (at_ : a = base + BitVec.ofNat 64 off) (bound : off + n ≤ size) :
    Span (writes (p.limit (Within rs))) a n := by
  subst at_
  have own := h.field off n bound
  refine ⟨own.1, fun i lt => ⟨(own.2 i lt).1, (own.2 i lt).2, _, mem, ?_⟩⟩
  have size := h.1
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

end BtcLean.Impl.ISA.X86.Wide
