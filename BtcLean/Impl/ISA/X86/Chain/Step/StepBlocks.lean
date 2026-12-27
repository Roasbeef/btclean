import BtcLean.Impl.ISA.X86.Chain.Step.StepHere

/-!
  # The blocks of a step of Core's chain activation on x86-64

  Checked claims:
  * `StepHere.grant`: the program gets a block from the allocator.
  * `StepHere.release`: the program returns some of its blocks.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fs b : Word} {r : Nat → Word} {m mid heap : Memory} {V : ChainView}
  {R ts rs gone new : List (Word × Nat)} {x y : Word} {S : StepPoint} {n : Nat}

/-- The program gets a block. -/
theorem StepHere.grant (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    (step : H.Grant rs mid heap n b) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ rs, Part q (stepStack r)) :
    StepHere p lib H W K A fs r m V R ts x y
      { S with blocks := (b, n) :: S.blocks, cost := S.cost + units n } heap := by
  obtain ⟨saved, _, off, reason, pair, flag⟩ := h.aside (.grant step) same fun q mem =>
    .inl (inside q mem)
  exact ⟨saved, h.run.grant step same step_deep inside, List.pairwise_cons.mpr ⟨fun q mem =>
    (unused_grant step).apart (h.run.own q mem).1, off⟩, reason, pair, flag⟩

/-- The program returns the blocks `gone`, and it keeps the blocks `new`. -/
theorem StepHere.release (h : StepHere p lib H W K A fs r m V R ts x y S mid)
    (step : Since H gone rs 0 mid heap) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ rs, Part q (stepStack r)) (some : ∀ q ∈ gone, 0 < q.2)
    (mine : ∀ q ∈ gone, q ∈ S.blocks) (sub : new.Sublist S.blocks)
    (left : ∀ q ∈ new, ∀ g ∈ gone, Apart g q) :
    StepHere p lib H W K A fs r m V R ts x y { S with blocks := new } heap := by
  have part : ∀ q ∈ gone ++ rs, Part q (stepStack r) ∨ Part q (slotPart r) ∨
      Part q (tempPart r) ∨ ∃ b ∈ S.blocks, Part q b := fun q mem =>
    (List.mem_append.mp mem).elim (fun mem => .inr (.inr (.inr ⟨q, mine q mem, .refl⟩)))
      fun mem => .inl (inside q mem)
  have clear := fun q mem => h.clear (part q mem)
  have cross := (List.pairwise_append.mp h.off).2.2
  have own (s : Word × Nat) (mem : s ∈ stepOwn r S.blocks) := h.run.own s mem
  have still {s : Word × Nat} (taken : H.Owned mid s.1 s.2) (off : ∀ q ∈ gone ++ rs, Apart q s) :
      Copy mid heap s.1 s.1 s.2 := keeps_copy step.keeps taken off
  have frame := still (used_part (own (highPart r) (by simp)).1 (by region :
    Part (savedPart r) (highPart r))) fun q mem => (clear q mem).1
  have given := still (own (r 1, 16) (by simp)).1 fun q mem => (clear q mem).2.1
  have byte := still (own (r 8, 1) (by simp)).1 fun q mem => (clear q mem).2.2.2
  obtain ⟨one, two⟩ := h.pair
  have flag := h.flag
  have small : (stepOwn r new).Sublist (stepOwn r S.blocks) := sub.append (.refl _)
  refine ⟨h.saved.copied same frame, (h.run.aside (Y := new) step same step_deep some
    (fun q mem => ?_) (fun q mem => ⟨q, List.mem_append_left _ (mine q mem), .refl⟩)
      (fun q mem => ⟨small.subset mem, fun g own => ?_⟩) fun q mem => sub.subset mem),
        h.off.sublist small, ?_, ⟨by x_fact, by x_fact⟩, by x_fact⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact .inr ⟨q, List.mem_append_left _ (mine q mem), .refl, .inr (mine q mem)⟩
    · exact .inl (inside q mem)
  · rcases List.mem_append.mp mem with mem | mem
    · exact left q mem g own
    · exact cross g (mine g own) q mem
  · refine h.reason.moved (rs := gone ++ rs) (news := []) (step.moved some (fun q mem =>
      ⟨q, mem, .refl⟩) (by simp)) (h.run.extra (A.verdict, 72) (.head _)).1 fun s mem q own' => ?_
    rcases List.mem_append.mp own' with own' | own'
    · exact ((own q (List.mem_append_left _ (mine q own'))).2 s
        (.tail _ (List.mem_append_left _ mem))).symm
    · exact ((h.run.extra s mem).2 _ (.head _)).mono (inside q own')

end BtcLean.Impl.ISA.X86.Chain
