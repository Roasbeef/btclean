import X86.Machine.Prog
import Tests.AxiomCommand

/-!
  # All answers to local processor choices

  The semantics can request a processor choice or an unspecified
  number when it writes undefined flags. Keep every such answer.
  The postcondition handles memory requests and normal returns.

  Checked claims:
  * Every resolution has at least one leaf satisfying the postcondition.
  * A continuation valid at all leaves preserves resolution.
-/

open X86
namespace BtcLean.Impl.ISA.X86.Rattle

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {α β : Type} {P : Prog α → Prop} {tree : Prog α}

/-- Every choice and every in-range reply leads to the required property. -/
inductive Resolves (post : Prog α → Prop) : Prog α → Prop where
  | done {t : Prog α} (h : post t) : Resolves post t
  | choice {d : Choice} {k : Bool → Prog α} (next : ∀ b, Resolves post (k b)) :
      Resolves post (.ask (.choice d) k)
  | any {n : Nat} {k : Nat → Prog α} (next : ∀ m, m ≤ n → Resolves post (k m)) :
      Resolves post (.ask (.any n) k)

/-- The universal property has a witness even when a numeric bound is zero. -/
theorem Resolves.exists_leaf (h : Resolves P tree) : ∃ t, P t := by
  induction h with
  | done h => exact ⟨_, h⟩
  | choice _ ih => exact ih false
  | any _ ih => exact ih 0 (Nat.zero_le _)

/-- Resolving every continuation at the leaves resolves the composed program. -/
theorem Resolves.bind (h : Resolves P tree) (f : α → Prog β) {Q : Prog β → Prop}
    (next : ∀ t, P t → Resolves Q (t.bind f)) : Resolves Q (tree.bind f) := by
  induction h with
  | done h => exact next _ h
  | choice _ ih => exact .choice ih
  | any _ ih => exact .any ih

/-- A postcondition implied at every leaf holds for the same choices. -/
theorem Resolves.mono (h : Resolves P tree) {Q : Prog α → Prop}
    (post : ∀ t, P t → Q t) : Resolves Q tree := by
  induction h with
  | done h => exact .done (post _ h)
  | choice _ ih => exact .choice ih
  | any _ ih => exact .any ih

#assert_axioms Resolves.exists_leaf
#assert_axioms Resolves.bind
#assert_axioms Resolves.mono

end BtcLean.Impl.ISA.X86.Rattle
