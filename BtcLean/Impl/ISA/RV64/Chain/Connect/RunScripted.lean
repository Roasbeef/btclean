import BtcLean.Impl.ISA.RV64.Chain.Connect.RunData
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState

/-!
# The state of `ConnectBlock` after a script check

Checked claims:

* `RunState.scripted`: the state after a call of `CheckInputScripts` for the next transaction.
* `RunState.unscripted`: the state after a coinbase, which has no such call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u w : Nat → Word} {cell a : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' F'' G T : List (Word × Nat)} {coins : UtxoSet} {o : RunOwn}
  {used k len i fees cost : Nat} {m heap out : Memory}

/-- The state after a call that fills the data object of the next transaction. The call may change
the caches for scripts. -/
theorem RunState.scripted
    (h : RunState V lib cell r C K F m a i cost fees coins used F' o len u heap)
    (lt : o.spent.length < o.count) (step : Through H (V.room (r 14)) F' T k heap out)
    (same : Frozen p heap out) (grown : Spread H heap F' F'') (view : V.holds (r 14) coins F'' out)
    (parts : ∀ q ∈ T, Part q o.next ∨ (∃ z ∈ connectScratch r, Part q z) ∨
      ∃ z ∈ K.ranges, Part q z) (caches : K.holds out)
    (outputs : SpentOutputs p H (o.next.1 + 264#64) G out)
    (new : ∀ g ∈ G, Gained H heap F' g ∧ H.Owned out g.1 g.2 ∧ ∀ f ∈ F'', Apart f g)
    (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins (used + k) F''
      { o with spent := o.spent ++ [G] } len w out := by
  have away : ∀ q ∈ T, ∀ f ∈ connectFixed r ++ connectVaried r, Apart q f := fun q hit f mem => by
    rcases parts q hit with part | ⟨z, scratch, part⟩ | ⟨z, scratch, part⟩
    · exact ((h.memory.over.away _ (.head _) o.dataBlock (List.mem_append_right _
        (.tail _ (.tail _ (.head _))))).mono (part.trans (RunOwn.next_part lt))).mono_right
          (connectKept_part f mem)
    · exact (connectScratch_apart z scratch f mem).mono part
    · exact ((h.off z scratch).mono part).mono_right (connectKept_part f mem)
  have frame := h.memory.frame step away
  refine ⟨h.regs.after kept, h.saved.copied same fun q mem => frame q (List.mem_append_left _ mem),
    h.numbers.copied fun q mem => frame q (List.mem_append_right _ (List.mem_of_mem_take
      (i := 3) mem)),
    h.memory.spent lt step same grown view (fun q hit => (parts q hit).imp_right fun part =>
      ⟨scratch_inside (T := [q]) (by simpa using part) q (.head _), ?_, ?_⟩) outputs new,
    caches, h.off⟩
  · exact away q hit (r 2 - 2224#64, 24) (by simp [connectVaried])
  · exact away q hit (r 2 - 2176#64, 24) (by simp [connectVaried])

/-- The state after a coinbase. Its data object stays empty. -/
theorem RunState.unscripted
    (h : RunState V lib cell r C K F m a i cost fees coins used F' o len u heap)
    (lt : o.spent.length < o.count) :
    RunState V lib cell r C K F m a i cost fees coins used F'
      { o with spent := o.spent ++ [[]] } len u heap :=
  ⟨h.regs, h.saved, h.numbers, h.memory.unspent lt, h.caches, h.off⟩

end BtcLean.Impl.ISA.RV64.Chain
