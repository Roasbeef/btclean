import BtcLean.Consensus.ConnectContext
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunMemory
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunNumbers
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunRegs
import BtcLean.Impl.ISA.RV64.Chain.Connect.Saved
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptCaches

/-!
# The state of `ConnectBlock` in the loop over the transactions

Between two calls the function has the addresses of its arguments in registers, the numbers of the
loop in its frame, and the memory of `RunMemory`.

Checked claims:

* `RunState.turn`: the state after code that changes registers only.
* `RunState.call`: the state after a call that may change the view.
* `RunState.stores`: the state after stores to the scratch parts of the stack.
* `RunState.count`: the state after a store of a new index, cost or fee.
* `RunState.resize`: the state after a call that may move the vector of heights.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u w : Nat → Word} {cell a a' : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' F'' T : List (Word × Nat)}
  {coins coins' : UtxoSet} {o : RunOwn} {spent k len i fees cost i' fees' cost' : Nat}
  {m heap out : Memory}

/-- The state in the loop. -/
structure RunState (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (C : ConnectContext) (K : ScriptCaches p H) (F : List (Word × Nat)) (m : Memory) (a : Word)
    (i cost fees : Nat) (coins : UtxoSet) (spent : Nat) (F' : List (Word × Nat)) (o : RunOwn)
    (len : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : RunRegs r a i u
  /-- The fixed parts of the frame. -/
  saved : ConnectSaved p lib cell r C.flags C.enforce o.data o.count heap
  /-- The numbers. -/
  numbers : RunNumbers r i cost fees heap
  /-- The memory. -/
  memory : RunMemory V r K.ranges F m coins spent F' o len heap
  /-- The caches for scripts. -/
  caches : K.holds heap
  /-- They are not on the stack. -/
  off : ∀ q ∈ K.ranges, Apart q (connectStack r)

/-- The caches for scripts after a step that may change the view, the vector of heights and the
stack. -/
theorem RunState.cached {gone : List (Word × Nat)}
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (step : Through H (V.room (r 14)) (F' ++ gone) T k heap out)
    (old : ∀ g ∈ gone, g = o.heightBlock) (same : Frozen p heap out)
    (parts : ∀ q ∈ T, Part q (connectStack r)) : K.holds out :=
  K.after h.caches same fun q mem => step.copy (h.memory.over.mine q (.tail _ mem)) fun f hit => by
    have away := h.memory.over.away q (.tail _ mem)
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact away f (List.mem_append_left _ hit)
      · exact away f (List.mem_append_right _ (old f hit ▸ .head _))
    · exact ((h.off q mem).symm).mono (parts f hit)

/-- The state after code that changes registers only. -/
theorem RunState.turn (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (regs : RunRegs r a' i w) :
    RunState V lib cell r C K F m a' i cost fees coins spent F' o len w heap :=
  ⟨regs, h.saved, h.numbers, h.memory, h.caches, h.off⟩

/-- A larger number of requests. -/
theorem RunState.less (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (le : spent ≤ k) : RunState V lib cell r C K F m a i cost fees coins k F' o len u heap :=
  ⟨h.regs, h.saved, h.numbers, { h.memory with over := h.memory.over.less le },
    h.caches, h.off⟩

/-- The state after a call. -/
theorem RunState.call (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (step : Through H (V.room (r 14)) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' F'') (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, ∃ z ∈ connectScratch r, Part q z)
    (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins' (spent + k) F'' o len w out := by
  have parts' : ∀ q ∈ T, (∃ z ∈ connectScratch r, Part q z) ∨ ∃ z ∈ K.ranges, Part q z :=
    fun q mem => .inl (parts q mem)
  have away := scratch_apart h.off parts'
  have frame := h.memory.frame step away
  refine ⟨h.regs.after kept, h.saved.copied same fun q mem => frame q (List.mem_append_left _ mem),
    h.numbers.copied fun q mem => frame q (List.mem_append_right _ (List.mem_of_mem_take
      (i := 3) mem)),
    h.memory.step step same grown view (scratch_inside parts') fun q mem => ⟨?_, ?_⟩,
    h.cached (gone := []) (by rwa [List.append_nil]) (by simp) same fun q mem => ?_, h.off⟩
  · exact away q mem (r 2 - 2224#64, 24) (by simp [connectVaried])
  · exact away q mem (r 2 - 2176#64, 24) (by simp [connectVaried])
  · obtain ⟨z, scratch, part⟩ := parts q mem
    exact part.trans (connectScratch_part z scratch)

/-- The state after a step that leaves the view alone. -/
theorem RunState.beside
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out)
    (parts : ∀ q ∈ T, ∃ z ∈ connectScratch r, Part q z)
    (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins (spent + k) F' o len w out := by
  have clear : ∀ q ∈ [] ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    obtain ⟨z, scratch, part⟩ := parts q (by simpa using mem)
    exact ((h.memory.over.away _ (.head _) f (List.mem_append_left _ inside)).mono_right
      (part.trans (connectScratch_part z scratch))).symm
  exact h.call (step.beside (V.room_after h.memory.over.view step same (by simp) clear)) same
    .refl (V.after h.memory.over.view step same (by simp) clear) parts kept

/-- The state after stores to the scratch parts of the stack. -/
theorem RunState.stores
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (stores : Changes T heap out) (same : Frozen p heap out)
    (parts : ∀ q ∈ T, ∃ z ∈ connectScratch r, Part q z)
    (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins spent F' o len w out :=
  h.beside (k := 0) (.changes stores fun q mem => by
    obtain ⟨z, scratch, part⟩ := parts q mem
    exact taken_part (h.memory.over.mine _ (.head _)) (part.trans (connectScratch_part z scratch)))
      same parts kept

/-- The state after stores of new numbers. -/
theorem RunState.count
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (stores : Changes (connectNumbers r) heap out)
    (same : Frozen p heap out) (regs : RunRegs r a' i' w)
    (numbers : RunNumbers r i' cost' fees' out) :
    RunState V lib cell r C K F m a' i' cost' fees' coins spent F' o len w out := by
  have parts : ∀ q ∈ connectNumbers r, q ∈ connectVaried r := by simp [connectVaried]
  have own : H.Owned heap (connectStack r).1 (connectStack r).2 :=
    h.memory.over.mine _ (.head _)
  have step : Since H [] _ 0 heap out := .changes stores fun q mem =>
    taken_part own (connectKept_part q (List.mem_append_right _ (parts q mem)))
  refine ⟨regs, h.saved.copied same fun q mem => ?_, numbers, h.memory.beside step same
    (fun q mem => ⟨_, .head _, connectKept_part q (List.mem_append_right _ (parts q mem))⟩) ?_,
    K.after h.caches same fun q mem => changes_copy stores fun t hit => ((h.off q mem).mono_right
      (connectKept_part t (List.mem_append_right _ (parts t hit)))).symm, h.off⟩
  · exact changes_copy stores fun t hit => connectVaried_apart t (parts t hit) q mem
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, by region, by region⟩

/-- The state after a call that may move the vector of heights to the block `b`. -/
theorem RunState.resize {gone : List (Word × Nat)} {b : Word} {room n : Nat}
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (step : Since H gone T k heap out) (old : ∀ g ∈ gone, g = o.heightBlock ∧ 0 < g.2)
    (same : Frozen p heap out)
    (parts : ∀ q ∈ T, q = (r 2 - 2176#64, 24) ∨ ∃ z ∈ connectScratch r, Part q z)
    (heights : HeightVector p H (r 2 - 2176#64) b room n out)
    (place : (b, 4 * room) = o.heightBlock ∨ Unused H heap (b, 4 * room))
    (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins (spent + k) F'
      { o with heights := b, room := room } n w out := by
  have within : ∀ q ∈ T, Part q (connectStack r) := fun q mem => by
    rcases parts q mem with rfl | ⟨z, scratch, part⟩
    · exact connectKept_part _ (by simp [connectVaried])
    · exact part.trans (connectScratch_part z scratch)
  have stackMem : connectStack r ∈ connectStack r :: K.ranges := .head _
  have clear : ∀ q ∈ gone ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (old q mem).1 ▸ (h.memory.over.gap _ (.head _) f inside).symm
    · exact ((h.memory.over.away _ stackMem f (List.mem_append_left _ inside)).mono_right
        (within q mem)).symm
  have some : ∀ g ∈ gone, 0 < g.2 := fun g mem => (old g mem).2
  have through : Through H (V.room (r 14)) (F' ++ gone) T k heap out :=
    step.through (fun g mem => ⟨g, List.mem_append_right _ mem, .refl⟩) some
      (V.room_after h.memory.over.view step same some clear)
  have frame (q : Word × Nat) (part : Part q (connectStack r))
      (off : ∀ z ∈ T, Apart z q) : Copy heap out q.1 q.1 q.2 := by
    refine through.copy (taken_part (h.memory.over.mine _ stackMem) part) fun z mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact (h.memory.over.away _ stackMem z (List.mem_append_left _ mem)).mono_right part
      · exact (h.memory.over.away _ stackMem z (List.mem_append_right _
          ((old z mem).1 ▸ .head _))).mono_right part
    · exact off z mem
  refine ⟨h.regs.after kept, h.saved.copied same fun q mem => ?_, h.numbers.copied fun q mem => ?_,
    h.memory.change through (fun g mem => (old g mem).1) same .refl
      (V.after h.memory.over.view step same some clear) (fun q mem => ⟨_, stackMem, within q mem⟩)
      (fun q mem => ?_) heights (place.imp_right fun new => ⟨new, fun f mem =>
        (new.apart (V.taken h.memory.over.view f mem)).symm⟩),
    h.cached through (fun g mem => (old g mem).1) same within, h.off⟩
  · refine frame q (connectKept_part q (List.mem_append_left _ mem)) fun z inside => ?_
    rcases parts z inside with rfl | ⟨y, scratch, part⟩
    · exact connectVaried_apart _ (by simp [connectVaried]) q mem
    · exact (connectScratch_apart y scratch q (List.mem_append_left _ mem)).mono part
  · have varied : q ∈ connectVaried r := List.mem_of_mem_take (i := 3) mem
    refine frame q (connectKept_part q (List.mem_append_right _ varied)) fun z inside => ?_
    rcases parts z inside with rfl | ⟨y, scratch, part⟩
    · revert q
      rv_each ⟨fun _ => by region, fun _ => by region, fun _ => by region⟩
    · exact (connectScratch_apart y scratch q (List.mem_append_right _ varied)).mono part
  · rcases parts q mem with rfl | ⟨y, scratch, part⟩
    · region
    · exact (connectScratch_apart y scratch _ (List.mem_append_right _ (by
        simp [connectVaried]))).mono part

end BtcLean.Impl.ISA.RV64.Chain
