import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyState
import BtcLean.Impl.ISA.X86.Chain.Tip.TipEnd

/-!
  # The references to the block of `ConnectTip` on x86-64

  Checked claims:
  * `ApplyState.joined`: the program can add a reference to the block of its caller, and then it has
    a block.
  * `ApplyState.counted`: the program can add a reference to the block in hand.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e mode code : Word} {c k z n : Nat}
  {m0 m mid : Memory} {r : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase}

/-- The program can add a reference to the block of its caller. -/
theorem ApplyState.joined
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (none : f.held = none) (few : i.refs ≤ 2 ^ 30) (live : T.control ≠ 0#64) :
    Owned (reads p) (writes p) 8 (T.control + 8#64, 8) ∧
      ∀ heap, Changes [(T.control + 8#64, 4)] mid heap →
        readLE heap (T.control + 8#64) 4 =
          ((readLE mid (T.control + 8#64) 4).setWidth 32 + 1#32).setWidth 64 →
            ApplyState p lib H C K T fs r m V R ts i mode code us
                { f with held := some ⟨T.most, T.block, T.control, 1⟩ } W own n heap ∧
              RangesKept H own mid heap ∧ Frozen (user p) mid heap := by
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨count, _, _⟩ := entry.calls.joins run.run.node none few live
  refine ⟨count, fun heap step after => ?_⟩
  have same : Frozen (user p) mid heap := changes_frozen step
    (List.forall_mem_singleton.mpr
      (show RV64.Span (writes p) (T.control + 8#64) 4 by region))
  have ⟨next, _, settled⟩ := state.1.changed
    (f' := { f with held := some ⟨T.most, T.block, T.control, 1⟩ }) step same fun _ _ node => by
    have ⟨_, ⟨s, inside, part⟩, holds⟩ := entry.calls.joins node none few live
    exact ⟨⟨s, inside, (show Part (T.control + 8#64, 4) (T.control + 8#64, 8) by region).trans
      part⟩, holds step after⟩
  have used : RangesKept H own mid heap :=
    settled.mono fun q mem => List.mem_append_left _ mem
  exact ⟨⟨next, state.2.settled (settled.mono fun q mem => List.mem_append_right _ mem)⟩, used,
    same⟩

/-- The program can add a reference to the block in hand. -/
theorem ApplyState.counted {h : TipBlock}
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f W own n mid)
    (held : f.held = some h) (few : h.refs < 2 ^ 30) :
    Owned (reads p) (writes p) 4 (h.control + 8#64, 4) ∧
      readLE mid (h.control + 8#64) 4 = BitVec.ofNat 64 h.refs ∧
        ∀ heap, Changes [(h.control + 8#64, 4)] mid heap →
          readLE heap (h.control + 8#64) 4 = BitVec.ofNat 64 (h.refs + 1) →
            ApplyState p lib H C K T fs r m V R ts i mode code us
                { f with held := some { h with refs := h.refs + 1 } } W own n heap ∧
              RangesKept H own mid heap ∧ Frozen (user p) mid heap := by
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨count, _, value, _⟩ := entry.calls.counts run.run.node held few
  refine ⟨count, value, fun heap step after => ?_⟩
  have same : Frozen (user p) mid heap := changes_frozen step
    (List.forall_mem_singleton.mpr
      (show RV64.Span (writes p) (h.control + 8#64) 4 by region))
  have ⟨next, _, settled⟩ := state.1.changed
    (f' := { f with held := some { h with refs := h.refs + 1 } }) step same fun _ _ node => by
    have ⟨_, inside, _, holds⟩ := entry.calls.counts node held few
    exact ⟨inside, holds step after⟩
  have used : RangesKept H own mid heap :=
    settled.mono fun q mem => List.mem_append_left _ mem
  exact ⟨⟨next, state.2.settled (settled.mono fun q mem => List.mem_append_right _ mem)⟩, used,
    same⟩

end BtcLean.Impl.ISA.X86.Chain
