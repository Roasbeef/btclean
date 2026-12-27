import BtcLean.Impl.ISA.RV64.Chain.Connect.EndOpen
import BtcLean.Impl.ISA.RV64.Chain.SinceGone

/-!
# `ConnectBlock` returns blocks that are not its own

A rejection in the loop copies the strings of the state of a transaction and returns them. The
blocks of these strings are new: they are apart from the view, from the blocks of the function and
from the objects of the caller. Returning them changes nothing that the function needs.

Checked claims:

* `HandingOver.discard`: the view stays as it is.
* `RunMemory.discard`: and so does the memory of the function.
* `EndOpen.discard`: and everything that the end of the function needs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v : Word} {V : CoinView p H}
  {B : BestView V} {K : ScriptCaches p H} {r : Nat → Word} {cell n c : Word}
  {pow : Consensus.PowParams} {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader}
  {rest : Branch} {t : FlagTree} {S F F' G C gone T : List (Word × Nat)} {coins : UtxoSet}
  {m heap out : Memory} {spent len k : Nat} {o : RunOwn} {x : Option Hash256}
  {site : ConnectSite B K r pow s b e rest n c t F m}

/-- The function returns blocks that are apart from the view and from its own blocks, and changes
some of the ranges `S`. -/
theorem HandingOver.discard (h : HandingOver V S v coins F m spent F' G heap)
    (step : Since H gone T k heap out) (same : Frozen p heap out)
    (fresh : ∀ x, H.taken m x → Outside F x → Outside gone x)
    (foreign : ∀ g ∈ gone, ∀ f ∈ F' ++ G, Apart g f) (sizes : ∀ g ∈ gone, 0 < g.2)
    (parts : ∀ q ∈ T, ∃ s ∈ S, Part q s) :
    HandingOver V S v coins F m (spent + k) F' G out := by
  have clear : ∀ q ∈ gone ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    rcases List.mem_append.mp mem with mem | mem
    · exact foreign q mem f (List.mem_append_left _ inside)
    · obtain ⟨s, from_, part⟩ := parts q mem
      exact ((h.away s from_ f (List.mem_append_left _ inside)).mono_right part).symm
  have view := V.after h.view step same sizes clear
  have room := V.room_after h.view step same sizes clear
  refine ⟨h.taken, h.off, ?_, h.same.trans same, h.grown, view, h.gap⟩
  refine ⟨fun x own gap => ?_, fun x own gap => ?_, fun a k some nonzero live gap => ?_,
    fun j all => ?_⟩
  · have inner : Outside F x := outside_iff.mpr fun f mem =>
      outside_iff.mp gap f (List.mem_append_left _ mem)
    have ranges : Outside (gone ++ T) x := outside_iff.mpr fun q mem hit => by
      rcases List.mem_append.mp mem with mem | mem
      · exact outside_iff.mp (fresh x own inner) q mem hit
      · obtain ⟨s, from_, part⟩ := parts q mem
        exact outside_iff.mp gap s (List.mem_append_right _ from_) (part x hit)
    have one := step.keeps x (h.step.used x own inner) ranges
    exact ⟨one.1.trans (h.step.keeps x own gap).1, one.2⟩
  · exact step.used x (h.step.used x own gap) (fresh x own gap)
  · refine step.blocks a k some nonzero (h.step.blocks a k some nonzero live gap) fun g mem eq => ?_
    have own : H.taken m a := by
      have := Heap.block_owned live 0 some
      rwa [BitVec.add_zero] at this
    refine outside_iff.mp (fresh a own gap) g mem ?_
    rw [eq, Hits, BitVec.sub_self]
    exact sizes g mem
  · exact room j (h.step.room (j + k) (by rwa [Nat.add_assoc, Nat.add_comm k]))

/-- The same for the memory of the function. -/
theorem RunMemory.discard (h : RunMemory V r C F m coins spent F' o len heap)
    (step : Since H gone T k heap out) (same : Frozen p heap out)
    (fresh : ∀ x, H.taken m x → Outside F x → Outside gone x)
    (foreign : ∀ g ∈ gone, ∀ f ∈ F' ++ (o.ranges ++ connectStack r :: C), Apart g f)
    (sizes : ∀ g ∈ gone, 0 < g.2) (parts : ∀ q ∈ T, Part q (connectStack r))
    (heads : ∀ q ∈ T, Apart q (r 2 - 2224#64, 24) ∧ Apart q (r 2 - 2176#64, 24)) :
    RunMemory V r C F m coins (spent + k) F' o len out := by
  have mine (g : Word × Nat) (mem : g ∈ gone) (f : Word × Nat) (from_ : f ∈ o.ranges) :
      Apart g f :=
    foreign g mem f (List.mem_append_right _ (List.mem_append_left _ from_))
  have stacked (g : Word × Nat) (mem : g ∈ gone) : Apart g (connectStack r) :=
    foreign g mem _ (List.mem_append_right _ (List.mem_append_right _ (.head _)))
  have seen (g : Word × Nat) (mem : g ∈ gone) (f : Word × Nat) (from_ : f ∈ F') : Apart g f :=
    foreign g mem f (List.mem_append_left _ from_)
  have below (q : Word × Nat) (mem : q ∈ T) : ∃ s ∈ connectStack r :: C, Part q s :=
    ⟨_, .head _, parts q mem⟩
  have clearF : ∀ q ∈ gone ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    rcases List.mem_append.mp mem with mem | mem
    · exact seen q mem f inside
    · exact ((h.over.away _ (.head _) f (List.mem_append_left _ inside)).mono_right
        (parts q mem)).symm
  have view := V.after h.over.view step same sizes clearF
  have through : Through H (V.room (r 14)) (F' ++ gone) T k heap out :=
    step.through (fun g mem => ⟨g, List.mem_append_right _ mem, .refl⟩) sizes
      (V.room_after h.over.view step same sizes clearF)
  have clear : ∀ g ∈ o.ranges, ∀ q ∈ (F' ++ gone) ++ T, Apart q g := fun g mem q hit => by
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact h.over.gap g mem q hit
      · exact mine q hit g mem
    · exact (h.over.away _ (.head _) g (List.mem_append_right _ mem)).symm.mono (parts q hit)
  have others (g : Word × Nat) (mem : g ∈ o.others) : g ∈ o.ranges := .tail _ mem
  have own : H.Owned heap (connectStack r).1 (connectStack r).2 := h.over.mine _ (.head _)
  have undoPart : Part (r 2 - 2224#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2224#64, 24) (by simp [connectVaried])
  have used (g : Word × Nat) (mem : g ∈ o.ranges) : H.Owned out g.1 g.2 :=
    through.owned (h.mine g mem) fun f hit => clear g mem f (List.mem_append_left _ hit)
  have lives {a : Word} {n : Nat} (mem : (a, n) ∈ o.ranges) (some : 0 < n) (nonzero : a ≠ 0#64)
      (live : H.block heap a n) : H.block out a n :=
    through.blocks a n some nonzero live (outside_apart (a := a) (n := n) (fun f hit =>
      clear _ mem f (List.mem_append_left _ hit)) (by rwa [Hits, BitVec.sub_self]))
  have undoMem : o.undoBlock ∈ o.others := .head _
  have dataMem : o.dataBlock ∈ o.others := .tail _ (.head _)
  have head : Copy heap out (r 2 - 2224#64) (r 2 - 2224#64) 24 :=
    through.copy (taken_part own undoPart) (List.forall_mem_append.mpr ⟨fun f mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (h.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right undoPart
      · exact (stacked f mem).mono_right undoPart, fun q mem => (heads q mem).1⟩)
  have rowPart : Part (o.undo, 24 * o.rows.length) o.undoBlock :=
    .head (Nat.mul_le_mul_left _ h.undoFit)
  have dataPart : Part (o.data, 296 * o.spent.length) o.dataBlock :=
    .head (Nat.mul_le_mul_left _ h.dataFit)
  have freshPart : Part (o.data + BitVec.ofNat 64 (296 * o.spent.length),
      296 * (o.count - o.spent.length)) o.dataBlock := part_slice (by
    have := h.dataFit
    omega)
  have undoFirst := h.undoFirst
  have undoLast := h.undoLast
  have undoEdge := h.undoEdge
  have some := h.some
  have handed : HandingOver V (connectStack r :: C) (r 14) coins F m (spent + k) F' o.ranges out :=
    h.over.discard step same fresh (fun g mem f inside => by
      rcases List.mem_append.mp inside with inside | inside
      · exact seen g mem f inside
      · exact mine g mem f inside) sizes below
  have heightPart : Part (r 2 - 2176#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2176#64, 24) (by simp [connectVaried])
  have heights : HeightVector p H (r 2 - 2176#64) o.heights o.room len out :=
    h.heights.through through (List.forall_mem_append.mpr ⟨fun f mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (h.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right heightPart
      · exact (stacked f mem).mono_right heightPart, fun q mem => (heads q mem).2⟩)
      fun f mem => by
        rcases List.mem_append.mp mem with mem | mem
        · exact h.over.gap _ (.head _) f mem
        · exact mine f mem _ (.head _)
  refine ⟨handed, used, h.gaps, h.some, h.undoOwn,
    fun more => ⟨(h.undoLive more).1, lives (others _ undoMem) (by omega) (h.undoLive more).1
      (h.undoLive more).2⟩, h.undoNone, by rv_fact, by rv_fact, by rv_fact, h.undoFit, ?_,
    h.dataOwn, ⟨h.dataLive.1, lives (others _ dataMem) (Nat.mul_pos (by decide) h.some)
      h.dataLive.1 h.dataLive.2⟩, h.dataFit, ?_, ?_, heights⟩
  · exact h.undo.through through (taken_part (h.mine _ (others _ undoMem)) rowPart)
      (fun q mem => (clear _ (others _ undoMem) q mem).mono_right rowPart) fun g mem =>
        clear g (others g (RunOwn.mem_others.mpr (.inr (.inr (.inl mem)))))
  · exact h.data.through through (taken_part (h.mine _ (others _ dataMem)) dataPart)
      (fun q mem => (clear _ (others _ dataMem) q mem).mono_right dataPart) fun g mem =>
        clear g (others g (RunOwn.mem_others.mpr (.inr (.inr (.inr mem)))))
  · exact fun i lt => (through.copy (taken_part (h.mine _ (others _ dataMem)) freshPart)
      (fun q mem => (clear _ (others _ dataMem) q mem).mono_right freshPart) i lt).trans
      (h.fresh i lt)

/-- The same for everything that the end of the function needs. -/
theorem EndOpen.discard (now : EndOpen site lib cell x coins spent F' o len heap)
    (step : Since H gone T k heap out) (same : Frozen p heap out)
    (fresh : ∀ y, H.taken m y → Outside F y → Outside gone y)
    (foreign : ∀ g ∈ gone,
      ∀ f ∈ F' ++ (o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n)), Apart g f)
    (sizes : ∀ g ∈ gone, 0 < g.2)
    (parts : ∀ q ∈ T, Part q (r 2 - 1051696#64, 1048592)) :
    EndOpen site lib cell x coins (spent + k) F' o len out := by
  have stack := site.stack
  have inside : ∀ q ∈ T, Part q (connectStack r) := fun q mem => (parts q mem).trans (by region)
  have scratch : ∀ q ∈ T, (∃ z ∈ connectScratch r, Part q z) ∨
      ∃ z ∈ K.ranges ++ connectOutside r n, Part q z := fun q mem =>
    .inl ⟨_, .head _, parts q mem⟩
  have apart := scratch_apart site.outside scratch
  have stacked (g : Word × Nat) (mem : g ∈ gone) : Apart g (connectStack r) :=
    foreign g mem _ (List.mem_append_right _ (List.mem_append_right _ (.head _)))
  have clearF : ∀ q ∈ gone ++ T, ∀ f ∈ F', Apart q f := fun q mem f from_ => by
    rcases List.mem_append.mp mem with mem | mem
    · exact foreign q mem f (List.mem_append_left _ from_)
    · exact ((now.memory.over.away _ (.head _) f (List.mem_append_left _ from_)).mono_right
        (inside q mem)).symm
  have kept (z : Word × Nat) (part : Part z (connectStack r))
      (off : ∀ q ∈ T, Apart q z) : Copy heap out z.1 z.1 z.2 :=
    step.kept (taken_part (now.memory.over.mine _ (.head _)) part)
      (fun g mem => (stacked g mem).mono_right part) off
  refine ⟨now.saved.copied same fun q mem => kept q
      (connectKept_part q (List.mem_append_left _ mem))
      fun t hit => apart t hit q (List.mem_append_left _ mem),
    now.memory.discard step same fresh foreign sizes inside fun q mem =>
      ⟨apart q mem _ (by simp [connectVaried]), apart q mem _ (by simp [connectVaried])⟩,
    K.after now.caches same fun q mem => ?_,
    fun h mem => B.after (now.best h mem) now.memory.over.view step same sizes clearF⟩
  have from_ : q ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_left _ mem)
  refine step.kept (now.memory.over.mine q from_) (fun g hit => foreign g hit q
    (List.mem_append_right _ (List.mem_append_right _ from_))) fun t hit => ?_
  exact ((site.cached q mem).symm).mono (inside t hit)

end BtcLean.Impl.ISA.RV64.Chain
