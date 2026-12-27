import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyMerge
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipLend
import BtcLean.Impl.ISA.RV64.Chain.Tip.TraceStep

/-!
  # The list of connected blocks in the hands of Core's `ConnectTip` on RV64

  Checked claims:
  * `ApplyState.lend`: the program takes the list from the node.
  * `ApplyState.give`: the program gives the list back with one more block.
  * `ApplyState.grant`, `ApplyState.release`: the program requests a block of memory and returns it.
  * `ApplyState.dispose`: the program returns the blocks of an object.
  * `ApplyState.deep`: the stack of the callees is in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C C' : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e a b mode code : Word}
  {c k z n s cap : Nat} {m0 m mid heap : Memory} {r : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own S X : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock} {h : TipBlock}

/-- The program takes the list of connected blocks from the node. -/
theorem ApplyState.lend
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap) :
    ∃ xs b cap, xs.length = i.news ∧ TraceAt p H T.trace b cap xs heap ∧
      ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
        (traceParts T.trace b cap ++ own) n heap := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  obtain ⟨xs, b, cap, Q, size, order, trace, gap, holds⟩ := entry.calls.lends run.run.node.rest
  refine ⟨xs, b, cap, size, trace, ⟨V', Q, calm, ?_⟩, reason⟩
  rw [List.append_assoc]
  exact run.lend (W' := (B xs).at f) order holds (by simpa using trace.gap) gap

/-- The program gives the list back with one more block. -/
theorem ApplyState.give
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T cell r m V R ts i mode code us f W
      (traceParts T.trace b cap ++ own) n heap) (held : f.held = some h) (refs : h.refs = 1)
    (trace : TraceAt p H T.trace b cap (xs ++ [h]) heap) :
    ApplyState p lib H C K T cell r m V R ts { i with news := i.news + 1 } mode code us
      { f with held := none } W own n heap := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  rw [List.append_assoc] at run
  exact ⟨⟨V', _, calm, run.give (W' := C.at { f with held := none })
    (entry.calls.takes run.run.node.rest held refs trace)⟩, reason⟩

/-- The program requests a block of memory. -/
theorem ApplyState.grant
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n mid)
    (step : H.Grant S mid heap s a) (same : Frozen p mid heap)
    (inside : ∀ q ∈ S, Part q (applyDeep r)) :
    ApplyState p lib H C K T cell r m V R ts i mode code us f W ((a, s) :: own) (n + units s)
        heap ∧
      RangesKept H own mid heap := by
  obtain ⟨tip, reason⟩ := state
  have next := tip.grant step same inside
  obtain ⟨_, _, _, run⟩ := tip
  have settled := run.still (as := []) (X := []) (bs := own ++ verdictParts T.verdict us)
    (.grant step) (by simp) fun q mem => .inl (inside q mem)
  exact ⟨⟨next, reason.settled (settled.mono fun q mem => List.mem_append_right _ mem)⟩,
    settled.mono fun q mem => List.mem_append_left _ mem⟩

/-- The program returns a block of memory. -/
theorem ApplyState.release
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W ((a, s) :: own) n mid)
    (step : H.Release S mid heap a s) (some : 0 < s) (same : Frozen p mid heap)
    (inside : ∀ q ∈ S, Part q (applyDeep r)) :
    ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap ∧
      RangesKept H own mid heap := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  have some : ∀ q ∈ [(a, s)], 0 < q.2 := List.forall_mem_singleton.mpr some
  have settled := run.still (as := []) (X := [(a, s)]) (bs := own ++ verdictParts T.verdict us)
    (.release step) some fun q mem => .inl (inside q mem)
  have next := run.release (as := []) (X := [(a, s)]) (bs := own ++ verdictParts T.verdict us)
    (.release step) same some fun q mem => .inl (inside q mem)
  exact ⟨⟨⟨V', R', calm, next⟩, reason.settled (settled.mono fun q mem =>
    List.mem_append_right _ mem)⟩, settled.mono fun q mem => List.mem_append_left _ mem⟩

/-- The program returns the blocks `X` of an object that it has. -/
theorem ApplyState.dispose
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W (X ++ own) n mid)
    (step : Since H X S 0 mid heap) (some : ∀ q ∈ X, 0 < q.2) (same : Frozen p mid heap)
    (inside : ∀ q ∈ S, Part q (applyDeep r)) :
    ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap ∧
      RangesKept H own mid heap := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  rw [List.append_assoc] at run
  have settled := run.still (as := []) (X := X) (bs := own ++ verdictParts T.verdict us)
    step some fun q mem => .inl (inside q mem)
  have next := run.release (as := []) (X := X) (bs := own ++ verdictParts T.verdict us)
    step same some fun q mem => .inl (inside q mem)
  exact ⟨⟨⟨V', R', calm, next⟩, reason.settled (settled.mono fun q mem =>
    List.mem_append_right _ mem)⟩, settled.mono fun q mem => List.mem_append_left _ mem⟩

/-- The stack of the callees is in use. -/
theorem ApplyState.deep
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f W own n heap) :
    H.Owned heap (applyDeep r).1 (applyDeep r).2 :=
  have ⟨⟨_, _, _, run⟩, _⟩ := state
  run.run.node.owned _ (.head _)

end BtcLean.Impl.ISA.RV64.Chain
