import BtcLean.Impl.ISA.RV64.CoreEvalPushPart
import BtcLean.Impl.ISA.RV64.CoreEvalPushSpare

/-!
  # One inlined release on RV64

  After the pushes the handlers release the vectors in the frame. An empty
  vector has no block, so the code jumps over the call.

  Checked claims:
  * `headerAfter`: the address of the next header.
  * `FreeEnter.free`: the code of a release removes the vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

/-- The header after the header with the index `i`. -/
theorem headerAfter (out : Word) (i : Nat) :
    out + word (24 * i) + 24#64 = out + word (24 * (i + 1)) := by
  rw [BitVec.add_assoc]
  exact congrArg (out + ·) (X86.Counts.add (24 * i) 24)

/-- The code from `Start` calls the release of the block of the vector in the
slot, unless the vector is empty. -/
def FreeEnter (Start : EvalCall → Word → Nat → State → Prop) (next back : Nat) (slot : Word)
    (keep : List (Nat × Word)) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃ptr : Word⦄ ⦃len : Nat⦄ ⦃u : State⦄, Start E ptr len u →
    Linked p u.mem → Room p 65776 1744 0 E.sp → readLE u.mem (E.sp + slot) 8 = ptr →
    readLE u.mem (E.sp + slot + 16#64) 8 = ptr + word len → (len = 0 ↔ ptr = 0) →
    CheckedArrives p u fun v => v.mem = u.mem ∧
      if len = 0 then Reach E next keep v else EvalHold E v.regs ∧ Regs keep v.regs ∧
        v.pc = (HeapService.delete).base ∧ v.regs 1 = evalEntry + BitVec.ofNat 64 back ∧
        v.regs 10 = ptr ∧ v.regs 11 = word len

/-- The code after the release. -/
def FreeBack (back next : Nat) (keep : List (Nat × Word)) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃r : Nat → Word⦄ ⦃m : Memory⦄, Linked p m → EvalHold E r →
    Regs keep r → CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 back, r, m⟩ fun v =>
      v.mem = m ∧ Reach E next keep v

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out t slot : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap back next : Nat} {last bytes : List UInt8} {rows : List StackRow}
  {vs : List Spare} {u : State} {post : State → Prop} {keep : List (Nat × Word)}
  {Start : EvalCall → Word → Nat → State → Prop}

/-- The two parts release the vector at the head of the list. -/
theorem FreeEnter.free (enter : FreeEnter Start next back slot keep)
    (after : FreeBack back next keep) (even : (evalEntry + BitVec.ofNat 64 back).toNat % 2 = 0)
    (kept : ∀ v ∈ keep, v.1 ∈ saved) (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap rows
      (⟨slot, t, bytes⟩ :: vs) []) (short : bytes.length ≤ 520) (site : Start E t bytes.length u)
    (done : ∀ v, Reach E next keep v →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs [] →
      Served p lib post v) : Served p lib post u :=
  h.free fixed short even kept (enter site)
    (fun _ _ linked hold regs => after linked hold regs) done

/-- The release of a vector with its block in X8. -/
macro "free_held " part:ident code:ident off:num : tactic => `(tactic| (
  intro p E ptr len u site linked room first stop null
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨⟨pcE, hold⟩, regs⟩, held⟩ := site
  dsimp only at *
  by_cases none : len = 0
  · rw [ite_eq_left none] at pcE
    refine ⟨_, .refl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨⟨pcE, hold⟩, regs⟩
  · rw [ite_eq_right none] at pcE
    have r8 := held none
    subst pcE
    simp only [Regs, List.forall_mem_cons] at regs
    have r2 := hold.all.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at stop
    refine enterSlice $part $code $off linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [r2, r8, stop, X86.Counts.distance]
    refine ⟨_, .refl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact ⟨hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, regs],
      by decide, rfl, rfl, rfl⟩))

/-- The release of a vector that is read from the frame. The last two numbers
count the blocks for an empty vector and for one with contents. -/
macro "free_read " part:ident code:ident off:num none:num some:num : tactic => `(tactic| (
  intro p E ptr len u site linked room first stop null
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at stop
  refine enterSlice $part $code $off linked rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · have zero : ptr = 0#64 := null.mp none
    subst zero
    rv_steps $none code ex room [r2, first, bne, beq_self_eq_true]
    refine ⟨_, .refl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩
  · have full : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    rv_steps $some code ex room [r2, first, stop, bne, full, X86.Counts.distance]
    refine ⟨_, .refl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact ⟨hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, regs],
      by decide, rfl, rfl, rfl⟩))

/-- The jump after a release. -/
macro "rv_free_back " part:ident code:ident off:num : tactic => `(tactic| (
  intro p E r m linked hold regs
  simp only [Regs, List.forall_mem_cons] at regs
  refine enterSlice $part $code $off linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [regs]
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
    by simp [Regs, put_apply, regs]⟩))

/-- The next instruction follows the call. -/
theorem FreeBack.here : FreeBack next next keep :=
  fun _ _ _ _ _ hold regs => ⟨_, .refl, rfl, ⟨rfl, hold⟩, regs⟩

end BtcLean.Impl.ISA.RV64.CoreEval
