import BtcLean.Impl.ISA.RV64.Chain.Connect.RunMemory

/-!
# The undo data of `ConnectBlock` in its loop

Checked claims:

* `RunMemory.undone`: the memory after a step that fills the next entry of the undo data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {V : CoinView p H} {r : Nat → Word}
  {K F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {o : RunOwn} {used k len : Nat}
  {row : Word × List (Coin × Word)} {m heap out : Memory}

/-- The next entry of the undo data. -/
abbrev RunOwn.entry (o : RunOwn) : Word × Nat :=
  (o.undo + BitVec.ofNat 64 (24 * o.rows.length), 24)

/-- The entry is in the block. -/
theorem RunOwn.entry_part {o : RunOwn} (lt : o.rows.length < o.count - 1) :
    Part o.entry o.undoBlock := part_slice (by omega)

/-- The program may write the entry. -/
theorem RunOwn.entry_own {o : RunOwn} (own : Owned p.readable p.writable 8 o.undoBlock)
    (lt : o.rows.length < o.count - 1) : Owned p.readable p.writable 8 o.entry := by
  have fits : 24 * o.rows.length + 24 ≤ 24 * (o.count - 1) := by omega
  refine ⟨⟨?_, own.read.field (24 * o.rows.length) 24 fits⟩,
    own.write.field (24 * o.rows.length) 24 fits⟩
  have := own.aligned
  dsimp only at this ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The blocks with one more entry. -/
theorem RunOwn.ranges_entry (o : RunOwn) (row : Word × List (Coin × Word)) :
    (RunOwn.ranges { o with rows := o.rows ++ [row] }).Perm
      (o.ranges ++ undoRanges row.1 row.2.length row.2) := by
  simp only [RunOwn.ranges, RunOwn.others, undoOwn_push, List.cons_append]
  refine .cons _ (.cons _ (.cons _ ?_))
  rw [List.append_assoc, List.append_assoc]
  exact .append_left _ List.perm_append_comm

/-- The memory after a step that fills the next entry of the undo data and may change the view. -/
theorem RunMemory.undone (h : RunMemory V r K F m coins used F' o len heap)
    (lt : o.rows.length < o.count - 1) (step : Through H (V.room (r 14)) F' T k heap out)
    (same : Frozen p heap out)
    (grown : Spread H heap F' (F'' ++ undoRanges row.1 row.2.length row.2))
    (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, Part q o.entry ∨ Part q (r 2 - 2216#64, 8) ∨
      (∃ s ∈ connectStack r :: K, Part q s) ∧ Apart q (r 2 - 2224#64, 24) ∧
        Apart q (r 2 - 2176#64, 24))
    (last : readLE out (r 2 - 2216#64) 8 = o.undo + BitVec.ofNat 64 (24 * (o.rows.length + 1)))
    (entry : UndoRow p H o.entry.1 row out)
    (gap : ∀ g ∈ undoRanges row.1 row.2.length row.2, ∀ f ∈ F'', Apart f g) :
    RunMemory V r K F m coins' (used + k) F'' { o with rows := o.rows ++ [row] } len out := by
  have inside := RunOwn.entry_part lt
  obtain ⟨heightGaps, gaps⟩ := List.pairwise_cons.mp h.gaps
  obtain ⟨undoGaps, gaps⟩ := List.pairwise_cons.mp gaps
  obtain ⟨dataGaps, -⟩ := List.pairwise_cons.mp gaps
  have dataMem : o.dataBlock ∈ o.ranges := .tail _ (.tail _ (.head _))
  have undoMem : o.undoBlock ∈ o.ranges := .tail _ (.head _)
  have view' (g : Word × Nat) (mem : g ∈ o.ranges) : ∀ f ∈ F', Apart f g := h.over.gap g mem
  have undoPart : Part (r 2 - 2224#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2224#64, 24) (by simp [connectVaried])
  have heightPart : Part (r 2 - 2176#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2176#64, 24) (by simp [connectVaried])
  have endPart : Part (r 2 - 2216#64, 8) (r 2 - 2224#64, 24) := by region
  -- The step is apart from every block that is apart from the entry.
  have clear (g : Word × Nat) (mem : g ∈ o.ranges) (off : Apart o.entry g) :
      ∀ q ∈ F' ++ T, Apart q g := fun q hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact view' g mem q hit
    · rcases parts q hit with part | part | ⟨⟨s, from_, part⟩, _⟩
      · exact off.mono part
      · exact (h.over.away _ (.head _) g (List.mem_append_right _ mem)).symm.mono
          (part.trans (endPart.trans undoPart))
      · exact (h.over.away s from_ g (List.mem_append_right _ mem)).symm.mono part
  have away {x : Word} {n : Nat} (part : Part (x, n) (connectStack r))
      (off : ∀ t ∈ T, Part t o.entry ∨ Apart t (x, n)) : Copy heap out x x n := by
    refine step.copy (taken_part (h.over.mine _ (.head _)) part) fun t hit => ?_
    rcases List.mem_append.mp hit with hit | hit
    · exact (h.over.away _ (.head _) t (List.mem_append_left _ hit)).mono_right part
    · rcases off t hit with own | off
      · exact ((h.over.away _ (.head _) _ (List.mem_append_right _ undoMem)).mono
          (own.trans inside)).mono_right part
      · exact off
  have heads {x : Word} (part : Part (x, 8) (r 2 - 2224#64, 24))
      (off : Apart (r 2 - 2216#64, 8) (x, 8)) : Copy heap out x x 8 :=
    away (part.trans undoPart) fun t hit => (parts t hit).imp_right fun other => by
      rcases other with own | ⟨_, one, _⟩
      · exact off.mono own
      · exact one.mono_right part
  have head := heads (x := r 2 - 2224#64) (by region) (by region)
  have tail := heads (x := r 2 - 2208#64) (by region) (by region)
  have used (g : Word × Nat) (mem : g ∈ o.ranges) : H.Owned out g.1 g.2 :=
    step.owned (h.mine g mem) (view' g mem)
  have lives {a : Word} {n : Nat} (mem : (a, n) ∈ o.ranges) (some : 0 < n) (nonzero : a ≠ 0#64)
      (live : H.block heap a n) : H.block out a n :=
    step.blocks a n some nonzero live (outside_apart (a := a) (n := n) (view' _ mem)
      (by rwa [Hits, BitVec.sub_self]))
  have dataOff := clear _ dataMem ((undoGaps _ (.head _)).mono inside)
  have ownOff (g : Word × Nat) (mem : g ∈ Chain.undoOwn o.rows ++ o.spent.flatten) :
      ∀ q ∈ F' ++ T, Apart q g :=
    clear g (.tail _ (.tail _ (.tail _ mem))) ((undoGaps g (.tail _ mem)).mono inside)
  have most := h.undoOwn.read.1
  dsimp only at most
  have perm := RunOwn.ranges_entry o row
  have rowsPart : Part (o.undo, 24 * o.rows.length) o.undoBlock :=
    .head (Nat.mul_le_mul_left _ h.undoFit)
  have before : ∀ q ∈ F' ++ T, Apart q (o.undo, 24 * o.rows.length) := fun q hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact (view' _ undoMem q hit).mono_right rowsPart
    · rcases parts q hit with part | part | ⟨⟨s, from_, part⟩, _⟩
      · have := slice_apart (a := o.undo) (o := 0) (k := 24 * o.rows.length)
          (q := 24 * o.rows.length) (j := 24) (by omega) (by omega)
        rw [BitVec.add_zero] at this
        exact this.mono part
      · exact ((h.over.away _ (.head _) _ (List.mem_append_right _ undoMem)).symm.mono
          (part.trans (endPart.trans undoPart))).mono_right rowsPart
      · exact ((h.over.away s from_ _ (List.mem_append_right _ undoMem)).symm.mono
          part).mono_right rowsPart
  have dataPart : Part (o.data, 296 * o.spent.length) o.dataBlock :=
    .head (Nat.mul_le_mul_left _ h.dataFit)
  have freshPart : Part (o.data + BitVec.ofNat 64 (296 * o.spent.length),
      296 * (o.count - o.spent.length)) o.dataBlock := part_slice (by
    have := h.dataFit
    omega)
  have undoFirst := h.undoFirst
  have undoEdge := h.undoEdge
  have some := h.some
  have size : (o.rows ++ [row]).length = o.rows.length + 1 := List.length_append
  refine ⟨?_, ?_, ?_, h.some, h.undoOwn, fun more => ⟨(h.undoLive more).1, lives undoMem (by omega)
    (h.undoLive more).1 (h.undoLive more).2⟩, h.undoNone, by rv_fact, by rwa [size],
    by rv_fact, size.trans_le lt, ?_, h.dataOwn, ⟨h.dataLive.1, lives dataMem
      (Nat.mul_pos (by decide) h.some) h.dataLive.1 h.dataLive.2⟩, h.dataFit, ?_, ?_, ?_⟩
  · refine (h.over.move step same grown view (fun q hit => ?_) h.mine gap).same_ranges
      fun g => perm.mem_iff
    rcases parts q hit with part | part | ⟨⟨s, from_, part⟩, _⟩
    · exact ⟨_, List.mem_append_left _ undoMem, part.trans inside⟩
    · exact ⟨_, List.mem_append_right _ (.head _), part.trans (endPart.trans undoPart)⟩
    · exact ⟨s, List.mem_append_right _ from_, part⟩
  · exact fun g mem => (List.mem_append.mp (perm.mem_iff.mp mem)).elim (used g) (entry.2.taken g)
  · refine (perm.pairwise_iff fun apart => apart.symm).mpr (List.pairwise_append.mpr
      ⟨h.gaps, entry.2.gaps, fun g mem q other => ?_⟩)
    exact (grown.apart (a := g.1) (n := g.2) (h.mine g mem) (view' g mem) q
      (List.mem_append_right _ other)).symm
  · exact (h.undo.through step (taken_part (h.mine _ undoMem) rowsPart) before fun g mem =>
      ownOff g (List.mem_append_left _ mem)).push entry
  · exact h.data.through step (taken_part (h.mine _ dataMem) dataPart)
      (fun q mem => (dataOff q mem).mono_right dataPart) fun g mem =>
        ownOff g (List.mem_append_right _ mem)
  · exact fun i lt => (step.copy (taken_part (h.mine _ dataMem) freshPart) (fun q mem =>
      (dataOff q mem).mono_right freshPart) i lt).trans (h.fresh i lt)
  · exact h.heights.through step (List.forall_mem_append.mpr ⟨fun f mem => (h.over.away _ (.head _)
      f (List.mem_append_left _ mem)).mono_right heightPart, fun t hit => by
        rcases parts t hit with own | part | ⟨_, _, off⟩
        · exact ((h.over.away _ (.head _) _ (List.mem_append_right _ undoMem)).mono
            (own.trans inside)).mono_right heightPart
        · exact Apart.mono (by region) part
        · exact off⟩) (view' _ (.head _))

end BtcLean.Impl.ISA.RV64.Chain
