import BtcLean.Impl.ISA.X86.VerifyUnlockPrefix

/-!
  # The x86-64 stack capacity after the first two pushes

  Reconstruct the exact capacity from the reached sequence of insertions.
  The first one uses a single slot. The next one has no spare capacity
  and doubles the array.

  Checked claims:
  * The first return with two items owns exactly two slots.
  * The interpreter has exactly two slots on entry to the locking
    OP_DUP when the unlocking stack contains two items.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary move fresh ptr buf data stop array address : Word}
  {live : Word → Prop} {response : State → Option State} {s t u v : State}
  {src endSig : Word} {program tail signature key : List UInt8}
  {items : StackItems.Items} {count : Nat}

open Eval.Payload.Sequence

private theorem early {h : Mark}
    (path : History p live response bias move sp low fs src endSig program s h) :
    0 < h.items.length ∧ (h.items.length ≤ 2 → h.count = h.items.length) := by
  obtain ⟨first, began, steps⟩ := path
  induction steps with
  | refl =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := began
    exact ⟨by simp, fun _ => rfl⟩
  | @tail h next _ step ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, insert, _⟩, rfl⟩ := step
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
    refine ⟨by omega, fun small => ?_⟩
    rw [Placed, ite_eq_left (ih.2 (by omega)).symm] at insert
    have := insert.1
    omega

/-- At the first interpreter return a pair of successful pushes
occupies all of its two-slot allocation. -/
theorem UnlockedSequence.pairCapacity
    (path : UnlockedSequence p live response bias move sp low fs canary src endSig r f m
      program array count items t) (size : items.length = 2) :
    count = 2 := by
  obtain ⟨_, _, _, _, _, ⟨h, history, _, _, cap, order, _⟩, _⟩ := path
  have two : h.items.length = 2 := order ▸ size
  exact cap.symm.trans ((early history).2 two.le |>.trans two)

/-- The checked scriptSig history forces a full two-slot array
at the locking OP_DUP handler when exactly two items survive. -/
theorem DupPrefix.capacity
    (path : DupPrefix p live response bias move sp low fs canary src endSig data stop r f m
      program tail array count items v) (size : items.length = 2) :
    count = 2 := by
  obtain ⟨_, _, run, _⟩ := path
  exact run.pairCapacity size

end BtcLean.Impl.ISA.X86.Verify
