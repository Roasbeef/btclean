import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunUndo

/-!
# The state of `ConnectBlock` with one more entry in the undo data

Checked claims:

* `RunState.undone`: the state after the function has filled the next entry and called
  `UpdateCoins`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {o : RunOwn}
  {row : Word × List (Coin × Word)} {used k len i fees cost : Nat} {m heap out : Memory}

/-- The state after a step that fills the next entry of the undo data and may change the view. -/
theorem RunState.undone
    (h : RunState V lib cell r C K F m a i cost fees coins used F' o len u heap)
    (lt : o.rows.length < o.count - 1) (step : Through H (V.room (r 14)) F' T k heap out)
    (same : Frozen p heap out)
    (grown : Spread H heap F' (F'' ++ undoRanges row.1 row.2.length row.2))
    (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, Part q o.entry ∨ Part q (r 2 - 2216#64, 8) ∨ ∃ z ∈ connectScratch r, Part q z)
    (last : readLE out (r 2 - 2216#64) 8 = o.undo + BitVec.ofNat 64 (24 * (o.rows.length + 1)))
    (entry : UndoRow p H o.entry.1 row out)
    (gap : ∀ g ∈ undoRanges row.1 row.2.length row.2, ∀ f ∈ F'', Apart f g) :
    RunState V lib cell r C K F m a i cost fees coins' (used + k) F''
      { o with rows := o.rows ++ [row] } len u out := by
  have inside := RunOwn.entry_part lt
  have undoMem : o.undoBlock ∈ o.ranges := .tail _ (.head _)
  have endPart : Part (r 2 - 2216#64, 8) (r 2 - 2224#64, 24) := by region
  have stackPart (q : Word × Nat) (mem : q ∈ T) :
      Part q o.entry ∨ Part q (connectStack r) := (parts q mem).imp_right fun part => by
    rcases part with part | ⟨z, scratch, part⟩
    · exact part.trans (endPart.trans (connectKept_part _ (by simp [connectVaried])))
    · exact part.trans (connectScratch_part z scratch)
  have numbers : ∀ q ∈ connectNumbers r, Apart (r 2 - 2224#64, 24) q := by
    rv_each ⟨by region, by region, by region⟩
  -- The step is apart from the parts of the frame that it keeps.
  have frame (q : Word × Nat) (mem : q ∈ connectFixed r ++ connectNumbers r) :
      Copy heap out q.1 q.1 q.2 := by
    have varied : q ∈ connectFixed r ++ connectVaried r := by
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ (List.mem_of_mem_take (i := 3) mem)
    have part := connectKept_part q varied
    refine step.copy (taken_part (h.memory.over.mine _ (.head _)) part) fun t hit => ?_
    rcases List.mem_append.mp hit with hit | hit
    · exact (h.memory.over.away _ (.head _) t (List.mem_append_left _ hit)).mono_right part
    · rcases parts t hit with own | own | ⟨z, scratch, own⟩
      · exact ((h.memory.over.away _ (.head _) _ (List.mem_append_right _ undoMem)).mono
          (own.trans inside)).mono_right part
      · refine Apart.mono ?_ (own.trans endPart)
        rcases List.mem_append.mp mem with mem | mem
        · exact connectVaried_apart _ (by simp [connectVaried]) q mem
        · exact numbers q mem
      · exact (connectScratch_apart z scratch q varied).mono own
  refine ⟨h.regs, h.saved.copied same fun q mem => frame q (List.mem_append_left _ mem),
    h.numbers.copied fun q mem => frame q (List.mem_append_right _ mem),
    h.memory.undone lt step same grown view (fun q hit => ?_) last entry gap,
    K.after h.caches same fun q mem => step.copy (h.memory.over.mine q (.tail _ mem))
      fun f hit => ?_, h.off⟩
  · refine (parts q hit).imp_right (Or.imp_right fun ⟨z, scratch, part⟩ =>
      ⟨⟨_, .head _, part.trans (connectScratch_part z scratch)⟩, ?_, ?_⟩)
    · exact (connectScratch_apart z scratch _ (List.mem_append_right _ (by
        simp [connectVaried]))).mono part
    · exact (connectScratch_apart z scratch _ (List.mem_append_right _ (by
        simp [connectVaried]))).mono part
  · have away := h.memory.over.away q (.tail _ mem)
    rcases List.mem_append.mp hit with hit | hit
    · exact away f (List.mem_append_left _ hit)
    · rcases stackPart f hit with own | part
      · exact (away _ (List.mem_append_right _ undoMem)).mono (own.trans inside)
      · exact ((h.off q mem).symm).mono part

end BtcLean.Impl.ISA.RV64.Chain
