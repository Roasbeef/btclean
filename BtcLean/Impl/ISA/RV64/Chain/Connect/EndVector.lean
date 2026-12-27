import BtcLean.Impl.ISA.RV64.Chain.Connect.EndOpen
import BtcLean.Impl.ISA.RV64.Chain.Connect.UndoVector

/-!
# The vectors of `ConnectBlock` after its loop

Checked claims:

* `EndOpen.undo`: the undo data in the frame is a vector with a block of its own.
* `EndOpen.owned_apart`: the blocks of the function are apart from its frame, from the view and from
  the objects of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u w : Nat → Word} {a cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {fees spent k len : Nat}
  {m mid heap out : Memory} {o : RunOwn} {site : ConnectSite B K r pow s b e rest n c t F m}
  {x y : Option Hash256} {post : State → Prop}

/-- The blocks of the function are apart from its frame and from the objects of the caller. -/
theorem EndOpen.owned_apart (now : EndOpen site lib cell x coins spent F' o len heap)
    {g : Word × Nat} (mem : g ∈ o.ranges) :
    ∀ q ∈ connectStack r :: (K.ranges ++ connectOutside r n), Apart q g := fun q inside =>
  (now.memory.over.away q inside g (List.mem_append_right _ mem)).symm

/-- The blocks of the undo data are among those of the function. -/
theorem undo_ranges {g : Word × Nat} (mem : g ∈ o.undoBlock :: undoOwn o.rows) : g ∈ o.ranges := by
  rw [RunOwn.mem_ranges]
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inl mem)))

/-- The undo data in the frame. -/
theorem EndOpen.undo (now : EndOpen site lib cell x coins spent F' o len heap) :
    UndoVector p H (r 2 - 2224#64) o.undo (o.count - 1) o.rows heap := by
  have part : Part (r 2 - 2224#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2224#64, 24) (by simp [connectVaried])
  have stack := site.stack
  have undoFirst := now.memory.undoFirst
  have undoLast := now.memory.undoLast
  have undoEdge := now.memory.undoEdge
  have some := now.memory.some
  refine ⟨by region, taken_part (now.memory.over.mine _ (.head _)) part, undoFirst,
    by rv_fact, by rv_fact, now.memory.undoFit, now.memory.undoOwn, ?_, now.memory.undo,
    ?_, fun g mem => ((now.owned_apart (undo_ranges mem) _ (.head _)).mono part).symm⟩
  · rcases Nat.lt_or_ge 1 o.count with more | one
    · exact .inr ⟨by omega, now.memory.undoLive more⟩
    · exact .inl ⟨by omega, now.memory.undoNone one⟩
  · refine now.memory.gaps.sublist (.cons _ ?_)
    unfold RunOwn.others
    exact (List.Sublist.cons _ (List.sublist_append_left ..)).cons_cons _

end BtcLean.Impl.ISA.RV64.Chain
