import BtcLean.Impl.ISA.RV64.Chain.Connect.ConnectSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyFlags
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState
import BtcLean.Impl.ISA.RV64.Chain.Connect.WideCaches

/-!
# The memory of `ConnectBlock` after its loop

After the loop the function changes the counters of the manager and the entry of the block in the
index. It still has its blocks, and it returns them at the end.

Checked claims:

* `RunState.ending`: the memory at the end of the loop, and at a rejection in the loop.
* `EndOpen.step`: the memory after a call that may change the view.
* `EndOpen.beside`: the memory after a step that leaves the view alone.
* `EndOpen.ready`: the block and the state for the verdict survive such steps.
* `EndOpen.slot`: so do the other parts of the frame.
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
  {F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {i cost fees spent k len : Nat}
  {m mid heap out : Memory} {o : RunOwn} {site : ConnectSite B K r pow s b e rest n c t F m}
  {x y : Option Hash256} {post : State → Prop}

/-- A range that the function may change after its loop. -/
def EndPlace (r : Nat → Word) (n : Word) (q : Word × Nat) : Prop :=
  (∃ z ∈ connectScratch r, Part q z) ∨ ∃ z ∈ connectOutside r n, Part q z

/-- The function has its frame and its blocks `o`, and the view stands for `coins`. The vector of
heights has the length `len`. If `x` is a hash, the view belongs to the block with this hash. -/
structure EndOpen (_ : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (x : Option Hash256) (coins : UtxoSet) (spent : Nat) (F' : List (Word × Nat)) (o : RunOwn)
    (len : Nat) (heap : Memory) : Prop where
  /-- The fixed parts of the frame. -/
  saved : ConnectSaved p lib cell r (mainContext s b).flags (mainContext s b).enforce o.data o.count
    heap
  /-- The view and the blocks. -/
  memory : RunMemory V r (K.ranges ++ connectOutside r n) F m coins spent F' o len heap
  /-- The caches for scripts. -/
  caches : K.holds heap
  /-- The best block. -/
  best : ∀ h ∈ x, B.best (r 14) h F' heap

/-- The function is at the offset `off`. The claim `hold` is about the registers and the memory
there. -/
def EndAt (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (x : Option Hash256) (coins : UtxoSet) (spent : Nat) (o : RunOwn) (len : Nat) (off : Word)
    (hold : (Nat → Word) → Memory → Prop) : State → Prop :=
  Reached (coreRV64ConnectBlockBase + off) fun u heap => EarlyRegs r u ∧ hold u heap ∧
    ∃ F', EndOpen site lib cell x coins spent F' o len heap

/-- The memory at the end of the loop. -/
theorem RunState.ending (now : RunState V lib cell r (mainContext s b)
    (K.wide (connectOutside r n) mid) F m a i cost fees coins spent F' o len u heap) :
    EndOpen site lib cell none coins spent F' o len heap :=
  ⟨now.saved, now.memory, now.caches.1, by simp⟩

/-- The places are in the ranges of the function. -/
theorem EndPlace.wide {q : Word × Nat} (h : EndPlace r n q) : (∃ z ∈ connectScratch r, Part q z) ∨
    ∃ z ∈ K.ranges ++ connectOutside r n, Part q z :=
  h.imp_right fun ⟨z, mem, part⟩ => ⟨z, List.mem_append_right _ mem, part⟩

/-- The other ranges are not on the stack. -/
theorem ConnectSite.outside (site : ConnectSite B K r pow s b e rest n c t F m) :
    ∀ q ∈ K.ranges ++ connectOutside r n, Apart q (connectStack r) := fun q mem =>
  (List.mem_append.mp mem).elim (site.cached q) fun mem => (site.gaps q mem).1

/-- The memory after a call that may change the view. -/
theorem EndOpen.step (now : EndOpen site lib cell x coins spent F' o len heap)
    (step : Through H (V.room (r 14)) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' F'') (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, EndPlace r n q) (best : ∀ h ∈ y, B.best (r 14) h F'' out) :
    EndOpen site lib cell y coins' (spent + k) F'' o len out := by
  have parts' := fun q mem => (parts q mem).wide (K := K)
  have away := scratch_apart site.outside parts'
  have frame := now.memory.frame step away
  refine ⟨now.saved.copied same fun q mem => frame q (List.mem_append_left _ mem),
    now.memory.step step same grown view (scratch_inside parts') fun q mem =>
      ⟨away q mem (r 2 - 2224#64, 24) (by simp [connectVaried]),
        away q mem (r 2 - 2176#64, 24) (by simp [connectVaried])⟩,
    K.after now.caches same fun q mem => ?_, best⟩
  have inside : q ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_left _ mem)
  refine step.copy (now.memory.over.mine q inside) fun f hit => ?_
  rcases List.mem_append.mp hit with hit | hit
  · exact now.memory.over.away q inside f (List.mem_append_left _ hit)
  · rcases parts f hit with ⟨z, scratch, part⟩ | ⟨z, outside, part⟩
    · exact (site.cached q mem).symm.mono (part.trans (connectScratch_part z scratch))
    · exact ((site.gaps z outside).2 q mem).mono part

/-- A step on these places leaves the ranges of the view alone. -/
theorem EndOpen.clear (now : EndOpen site lib cell x coins spent F' o len heap)
    (parts : ∀ q ∈ T, EndPlace r n q) : ∀ q ∈ [] ++ T, ∀ f ∈ F', Apart q f := by
  intro q mem f inside
  rcases parts q (by simpa using mem) with ⟨z, scratch, part⟩ | ⟨z, outside, part⟩
  · exact ((now.memory.over.away _ (.head _) f (List.mem_append_left _ inside)).mono_right
      (part.trans (connectScratch_part z scratch))).symm
  · exact ((now.memory.over.away z (.tail _ (List.mem_append_right _ outside)) f
      (List.mem_append_left _ inside)).mono_right part).symm

/-- Such a step is one that may change the view. -/
theorem EndOpen.through (now : EndOpen site lib cell x coins spent F' o len heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out)
    (parts : ∀ q ∈ T, EndPlace r n q) : Through H (V.room (r 14)) F' T k heap out :=
  step.beside (V.room_after now.memory.over.view step same (by simp) (now.clear parts))

/-- The memory after a step that leaves the view alone. -/
theorem EndOpen.beside (now : EndOpen site lib cell x coins spent F' o len heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out)
    (parts : ∀ q ∈ T, EndPlace r n q) : EndOpen site lib cell x coins (spent + k) F' o len out :=
  now.step (now.through step same parts) same .refl
    (V.after now.memory.over.view step same (by simp) (now.clear parts)) parts fun h mem =>
      B.after (now.best h mem) now.memory.over.view step same (by simp) (now.clear parts)

/-- Stores to these places are a step of the heap. -/
theorem EndOpen.since (now : EndOpen site lib cell x coins spent F' o len heap)
    (stores : Changes T heap out) (parts : ∀ q ∈ T, EndPlace r n q) : Since H [] T 0 heap out :=
  .changes stores fun q mem => by
    rcases parts q mem with ⟨z, scratch, part⟩ | ⟨z, outside, part⟩
    · exact taken_part (now.memory.over.mine _ (.head _))
        (part.trans (connectScratch_part z scratch))
    · exact taken_part (now.memory.over.mine z (.tail _ (List.mem_append_right _ outside))) part

/-- The memory after stores. -/
theorem EndOpen.stores (now : EndOpen site lib cell x coins spent F' o len heap)
    (stores : Changes T heap out) (same : Frozen p heap out) (parts : ∀ q ∈ T, EndPlace r n q) :
    EndOpen site lib cell x coins spent F' o len out :=
  now.beside (now.since stores parts) same parts

/-- Another part of the frame survives such a call. -/
theorem EndOpen.slot {z : Word × Nat} (now : EndOpen site lib cell x coins spent F' o len heap)
    (step : Through H (V.room (r 14)) F' T k heap out) (part : Part z (connectStack r))
    (away : ∀ q ∈ T, Apart q z ∨ ∃ y ∈ connectOutside r n, Part q y) :
    Copy heap out z.1 z.1 z.2 := by
  refine step.copy (taken_part (now.memory.over.mine _ (.head _)) part) fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact (now.memory.over.away _ (.head _) q (List.mem_append_left _ mem)).mono_right part
  · rcases away q mem with off | ⟨y, outside, sub⟩
    · exact off
    · exact ((site.gaps y outside).1.mono sub).mono_right part

/-- The block and the state for the verdict survive such a call. -/
theorem EndOpen.ready (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (step : Through H (V.room (r 14)) F' T k heap out) (same : Frozen p heap out)
    (away : ∀ q ∈ T, (∃ z ∈ connectScratch r, Part q z) ∨
      Apart q (r 11 + 104#64, 3) ∧ Apart q (r 12, 72)) :
    BlockReady p H pow b (r 11) (r 12) c out := by
  have wide {z : Word × Nat} (mem : z ∈ connectOutside r n) :
      z ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ mem)
  have off {z : Word × Nat} (mem : z ∈ connectOutside r n)
      (gap : ∀ q ∈ T, (∃ y ∈ connectScratch r, Part q y) ∨ Apart q z) :
      ∀ q ∈ F' ++ T, Apart q z := by
    intro q hit
    rcases List.mem_append.mp hit with hit | hit
    · exact now.memory.over.away z (wide mem) q (List.mem_append_left _ hit)
    · rcases gap q hit with ⟨y, scratch, part⟩ | off
      · exact (site.gaps z mem).1.symm.mono (part.trans (connectScratch_part y scratch))
      · exact off
  have own {z : Word × Nat} (mem : z ∈ connectOutside r n) := now.memory.over.mine z (wide mem)
  have one := off flags_outside fun q hit => (away q hit).imp_right (·.1)
  have two := off verdict_outside fun q hit => (away q hit).imp_right (·.2)
  exact ready.after same (step.copy (own flags_outside) one) (step.copy (own verdict_outside) two)
    (step.owned (own flags_outside) fun f hit => one f (List.mem_append_left _ hit))
    (step.owned (own verdict_outside) fun f hit => two f (List.mem_append_left _ hit))

end BtcLean.Impl.ISA.RV64.Chain
