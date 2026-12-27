import BtcLean.Impl.ISA.RV64.Chain.StateInvalid
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The result of a check with a state in Core on x86-64

  Checked claims:
  * `Ruled.keeps`: a check changes only its stack, the state, the ranges of the caller and new
    blocks.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since RejectedState)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {m heap : Memory}

/-- The result of a check of `P`. The low byte of RAX is 1 if `P` holds. Otherwise the byte is 0,
and the state at `st` has the code `code`. The function uses the stack `S` and `c` requests. If
`P` holds, it can also change the ranges `ok`. -/
def Ruled (p : Permissions) (H : Heap (UserData p)) (P : Prop) (st code : Word)
    (ok : List (Word × Nat)) (S : Word × Nat) (c : Nat) (m : Memory) (q : Nat → Word)
    (heap : Memory) : Prop :=
  (P ∧ (q 0).setWidth 8 = 1#8 ∧ Since H [] (ok ++ [S]) c m heap) ∨
    (¬P ∧ (q 0).setWidth 8 = 0#8 ∧ Since H [] [(st, 72), S] c m heap ∧
      RejectedState (user p) H st code m heap)

/-- The ranges of the check. -/
abbrev ruledRanges (st : Word) (ok : List (Word × Nat)) (S : Word × Nat) : List (Word × Nat) :=
  (st, 72) :: S :: ok

/-- The bytes that a check keeps. -/
theorem Ruled.keeps {P : Prop} {st code : Word} {ok : List (Word × Nat)} {S : Word × Nat} {c : Nat}
    {q : Nat → Word} (h : Ruled p H P st code ok S c m q heap) :
    H.Keeps (ruledRanges st ok S) m heap := by
  rcases h with ⟨_, _, step⟩ | ⟨_, _, step, _⟩
  all_goals
    refine (step.parts fun q mem => ⟨q, ?_, .refl⟩).keeps
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto

end BtcLean.Impl.ISA.X86.Chain
