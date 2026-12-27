import BtcLean.Consensus.ConnectContext
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunMemory
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunNumbers
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunRegs
import BtcLean.Impl.ISA.RV64.Chain.Connect.Saved

/-!
# The state of `ConnectBlock` in the loop over the transactions

Between two calls the function has the addresses of its arguments in registers, the numbers of the
loop in its frame, and the memory of `RunMemory`.

Checked claims:

* `RunState.turn`: the state after code that changes registers only.
* `RunState.call`: the state after a call that may change the view.
* `RunState.stores`: the state after stores to the scratch parts of the stack.
* `RunState.count`: the state after a store of a new index, cost or fee.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u w : Nat → Word} {cell a a' : Word} {C : ConnectContext} {K F F' F'' T : List (Word × Nat)}
  {coins coins' : UtxoSet} {o : RunOwn} {spent k len i fees cost i' fees' cost' : Nat}
  {m heap out : Memory}

/-- The state in the loop. -/
structure RunState (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (C : ConnectContext) (K F : List (Word × Nat)) (m : Memory) (a : Word) (i cost fees : Nat)
    (coins : UtxoSet) (spent : Nat) (F' : List (Word × Nat)) (o : RunOwn) (len : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : RunRegs r a i u
  /-- The fixed parts of the frame. -/
  saved : ConnectSaved p lib cell r C.flags C.enforce o.data o.count heap
  /-- The numbers. -/
  numbers : RunNumbers r i cost fees heap
  /-- The memory. -/
  memory : RunMemory V r K F m coins spent F' o len heap

/-- The state after code that changes registers only. -/
theorem RunState.turn (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (regs : RunRegs r a' i w) :
    RunState V lib cell r C K F m a' i cost fees coins spent F' o len w heap :=
  ⟨regs, h.saved, h.numbers, h.memory⟩

/-- The state after a call. -/
theorem RunState.call (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (off : ∀ q ∈ K, Apart q (connectStack r))
    (step : Through H (V.room (r 14)) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' F'') (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, (∃ z ∈ connectScratch r, Part q z) ∨ ∃ z ∈ K, Part q z)
    (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins' (spent + k) F'' o len w out := by
  have away := scratch_apart off parts
  have frame := h.memory.frame step away
  refine ⟨h.regs.after kept, h.saved.copied same fun q mem => frame q (List.mem_append_left _ mem),
    h.numbers.copied fun q mem => frame q (List.mem_append_right _ mem),
    h.memory.step step same grown view (scratch_inside parts) fun q mem => ⟨?_, ?_⟩⟩
  · exact away q mem (r 2 - 2224#64, 24) (by simp [connectVaried])
  · exact away q mem (r 2 - 2176#64, 24) (by simp [connectVaried])

/-- The state after a step that leaves the view alone. -/
theorem RunState.beside
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (off : ∀ q ∈ K, Apart q (connectStack r)) (step : Since H [] T k heap out)
    (same : Frozen p heap out)
    (parts : ∀ q ∈ T, (∃ z ∈ connectScratch r, Part q z) ∨ ∃ z ∈ K, Part q z)
    (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins (spent + k) F' o len w out := by
  have clear : ∀ q ∈ [] ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    obtain ⟨s, from_, part⟩ := scratch_inside parts q (by simpa using mem)
    exact ((h.memory.over.away s from_ f (List.mem_append_left _ inside)).mono_right part).symm
  exact h.call off (step.beside (V.room_after h.memory.over.view step same (by simp) clear)) same
    .refl (V.after h.memory.over.view step same (by simp) clear) parts kept

/-- The state after stores to the scratch parts of the stack. -/
theorem RunState.stores
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (off : ∀ q ∈ K, Apart q (connectStack r)) (stores : Changes T heap out)
    (same : Frozen p heap out) (parts : ∀ q ∈ T, ∃ z ∈ connectScratch r, Part q z)
    (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins spent F' o len w out :=
  h.beside (k := 0) off (.changes stores fun q mem => by
    obtain ⟨z, scratch, part⟩ := parts q mem
    exact taken_part (h.memory.over.mine _ (.head _)) (part.trans (connectScratch_part z scratch)))
      same (fun q mem => .inl (parts q mem)) kept

/-- The state after stores of new numbers. -/
theorem RunState.count
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (stores : Changes [(r 2 - 3104#64, 8), (r 2 - 3072#64, 8), (r 2 - 2992#64, 8)] heap out)
    (same : Frozen p heap out) (regs : RunRegs r a' i' w)
    (numbers : RunNumbers r i' cost' fees' out) :
    RunState V lib cell r C K F m a' i' cost' fees' coins spent F' o len w out := by
  have parts : ∀ q ∈ [(r 2 - 3104#64, 8), (r 2 - 3072#64, 8), (r 2 - 2992#64, 8)],
      q ∈ connectVaried r := by simp [connectVaried]
  have own : H.Owned heap (connectStack r).1 (connectStack r).2 :=
    h.memory.over.mine _ (.head _)
  have step : Since H [] _ 0 heap out := .changes stores fun q mem =>
    taken_part own (connectKept_part q (List.mem_append_right _ (parts q mem)))
  refine ⟨regs, h.saved.copied same fun q mem => ?_, numbers, h.memory.beside step same
    (fun q mem => ⟨_, .head _, connectKept_part q (List.mem_append_right _ (parts q mem))⟩) ?_⟩
  · exact changes_copy stores fun t hit => connectVaried_apart t (parts t hit) q mem
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, by region, by region⟩

end BtcLean.Impl.ISA.RV64.Chain
