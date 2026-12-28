import BtcLean.Impl.ISA.RV64.Chain.Tip.RangesKept
import BtcLean.Impl.ISA.X86.Chain.Tip.TipRun

/-!
  # Steps of the program in the ranges of the node on x86-64

  The program may change some words of the node itself, such as the counters for times.

  Checked claims:
  * `TipRun.within`: the state after a store into the ranges of the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H}
  {K : ChainPlace} {fs : Word} {r : Nat → Word} {m mid heap : Memory} {Q : Word × Nat}
  {rs R own S : List (Word × Nat)} {i : Stage} {V : ChainView} {n : Nat}

/-- The program has stored values in the ranges `R` of the node, and the rest of the node still
holds. Then the state is as before, and the own ranges keep their bytes and blocks. -/
theorem TipRun.within (h : TipRun p lib H W K fs r m Q rs i V R own n mid)
    (step : Changes S mid heap) (inside : ∀ q ∈ S, RV64.Span (writes p) q.1 q.2 ∧ ∃ s ∈ R, Part q s)
    (holds : W.Holds i V R heap) :
    TipRun p lib H W K fs r m Q rs i V R own n heap ∧
      RangesKept H (topPart r :: own) mid heap := by
  have node := h.run.node
  have same : Frozen (user p) mid heap := changes_frozen step fun q mem => (inside q mem).1
  have since : Since H [] S 0 mid heap := .changes step fun q mem =>
    have ⟨_, _, other, part⟩ := inside q mem
    used_part (node.used _ other) part
  have away (q : Word × Nat) (mem : q ∈ topPart r :: own) : ∀ s ∈ [] ++ S, Apart s q := by
    intro s other
    obtain ⟨_, t, mine, part⟩ := inside s other
    exact ((h.run.own q mem).2 t (.tail _ (List.mem_append_right _
      (List.mem_append_right _ mine)))).mono part
  have settled : RangesKept H (topPart r :: own) mid heap :=
    since.settled (by simp) (fun q mem => (h.run.own q mem).1) away
  refine ⟨⟨h.saved.copied same (settled.copies _ (.head _)), ⟨h.run.later.frozen same,
    ⟨node.chain.aside since fun q mem => .inr fun s other => ?_, node.blame, holds, fun q mem =>
      since.owned (node.used q mem), node.clear⟩, by simp, fun q mem =>
        ⟨since.owned (h.run.own q mem).1, (h.run.own q mem).2⟩, ?_⟩, h.off, h.deep, h.stack⟩,
          settled⟩
  · obtain ⟨_, t, mine, part⟩ := inside q mem
    exact (node.clear t mine s other).symm.mono part
  · have done : Moved H ([] ++ S) 0 mid heap [] :=
      since.moved (by simp) (fun q mem => ⟨q, mem, .refl⟩) (by simp)
    refine (h.run.moved.trans done fun q mem => ?_).owns fun q mem =>
      ⟨q, List.mem_append_right _ mem, .refl⟩
    obtain ⟨_, t, mine, part⟩ := inside q mem
    exact ⟨t, by simp [mine], part⟩

end BtcLean.Impl.ISA.X86.Chain
