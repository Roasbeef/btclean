import BtcLean.Impl.ISA.RV64.Chain.Connect.RunMemory

/-!
# The data objects of `ConnectBlock` in its loop

Checked claims:

* `RunMemory.spent`: the memory after a step that fills the data object of the next transaction.
* `zero_word`: a word among zero bytes is zero.
* `RunMemory.unspent`: the object of a coinbase stays empty.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {V : CoinView p H} {r : Nat → Word}
  {K F F' F'' G T : List (Word × Nat)} {coins : UtxoSet} {o : RunOwn} {used k len : Nat}
  {m heap out : Memory}

/-- The data object of the next transaction. -/
abbrev RunOwn.next (o : RunOwn) : Word × Nat :=
  (o.data + BitVec.ofNat 64 (296 * o.spent.length), 296)

/-- The object is in the block. -/
theorem RunOwn.next_part {o : RunOwn} (lt : o.spent.length < o.count) : Part o.next o.dataBlock :=
  part_slice (by omega)

/-- The program may write the object. -/
theorem RunOwn.next_own {o : RunOwn} (own : Owned p.readable p.writable 8 o.dataBlock)
    (lt : o.spent.length < o.count) : Owned p.readable p.writable 8 o.next := by
  have fits : 296 * o.spent.length + 296 ≤ 296 * o.count := by omega
  refine ⟨⟨?_, own.read.field (296 * o.spent.length) 296 fits⟩,
    own.write.field (296 * o.spent.length) 296 fits⟩
  have := own.aligned
  dsimp only at this ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- One more object makes the list of the blocks longer. -/
theorem RunOwn.ranges_spent (o : RunOwn) (G : List (Word × Nat)) :
    RunOwn.ranges { o with spent := o.spent ++ [G] } = o.ranges ++ G := by
  simp [RunOwn.ranges, RunOwn.others]

/-- The blocks of an object are apart from each other. -/
private theorem spent_gaps {a : Word} (h : SpentOutputs p H a G out) : G.Pairwise Apart := by
  rcases h with ⟨rfl, _⟩ | ⟨b, outs, rfl, _, _, _, outputs⟩
  · exact .nil
  · exact outputs.gaps

/-- The memory after a step that fills the data object of the next transaction. The object gets the
new blocks `G`. -/
theorem RunMemory.spent (h : RunMemory V r K F m coins used F' o len heap)
    (lt : o.spent.length < o.count) (step : Through H (V.room (r 14)) F' T k heap out)
    (same : Frozen p heap out) (grown : Spread H heap F' F'') (view : V.holds (r 14) coins F'' out)
    (parts : ∀ q ∈ T, Part q o.next ∨ (∃ s ∈ connectStack r :: K, Part q s) ∧
      Apart q (r 2 - 2224#64, 24) ∧ Apart q (r 2 - 2176#64, 24))
    (outputs : SpentOutputs p H (o.next.1 + 264#64) G out)
    (new : ∀ g ∈ G, Gained H heap F' g ∧ H.Owned out g.1 g.2 ∧ ∀ f ∈ F'', Apart f g) :
    RunMemory V r K F m coins (used + k) F'' { o with spent := o.spent ++ [G] } len out := by
  have row := RunOwn.next_part lt
  obtain ⟨heightGaps, gaps⟩ := List.pairwise_cons.mp h.gaps
  obtain ⟨undoGaps, gaps⟩ := List.pairwise_cons.mp gaps
  obtain ⟨dataGaps, -⟩ := List.pairwise_cons.mp gaps
  have dataMem : o.dataBlock ∈ o.ranges := .tail _ (.tail _ (.head _))
  have undoMem : o.undoBlock ∈ o.ranges := .tail _ (.head _)
  have view' (g : Word × Nat) (mem : g ∈ o.ranges) : ∀ f ∈ F', Apart f g := h.over.gap g mem
  -- The step is apart from every block that is apart from the data object.
  have clear (g : Word × Nat) (mem : g ∈ o.ranges) (off : Apart o.next g) :
      ∀ q ∈ F' ++ T, Apart q g := fun q hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact view' g mem q hit
    · rcases parts q hit with part | ⟨⟨s, from_, part⟩, _⟩
      · exact off.mono part
      · exact (h.over.away s from_ g (List.mem_append_right _ mem)).symm.mono part
  have away (q : Word × Nat) (part : Part q (connectStack r))
      (off : ∀ t ∈ T, Part t o.next ∨ Apart t q) : Copy heap out q.1 q.1 q.2 := by
    refine step.copy (taken_part (h.over.mine _ (.head _)) part) fun t hit => ?_
    rcases List.mem_append.mp hit with hit | hit
    · exact (h.over.away _ (.head _) t (List.mem_append_left _ hit)).mono_right part
    · rcases off t hit with inside | off
      · exact ((h.over.away _ (.head _) _ (List.mem_append_right _ dataMem)).mono
          (inside.trans row)).mono_right part
      · exact off
  have undoPart : Part (r 2 - 2224#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2224#64, 24) (by simp [connectVaried])
  have heightPart : Part (r 2 - 2176#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2176#64, 24) (by simp [connectVaried])
  have head : Copy heap out (r 2 - 2224#64) (r 2 - 2224#64) 24 :=
    away (r 2 - 2224#64, 24) undoPart fun t hit => (parts t hit).imp_right (·.2.1)
  have used (g : Word × Nat) (mem : g ∈ o.ranges) : H.Owned out g.1 g.2 :=
    step.owned (h.mine g mem) (view' g mem)
  have lives {a : Word} {n : Nat} (mem : (a, n) ∈ o.ranges) (some : 0 < n) (nonzero : a ≠ 0#64)
      (live : H.block heap a n) : H.block out a n :=
    step.blocks a n some nonzero live (outside_apart (a := a) (n := n) (view' _ mem)
      (by rwa [Hits, BitVec.sub_self]))
  have undoOff := clear _ undoMem ((undoGaps _ (.head _)).symm.mono row)
  have rowsPart : Part (o.undo, 24 * o.rows.length) o.undoBlock :=
    .head (Nat.mul_le_mul_left _ h.undoFit)
  have ownOff (g : Word × Nat) (mem : g ∈ Chain.undoOwn o.rows ++ o.spent.flatten) :
      ∀ q ∈ F' ++ T, Apart q g :=
    clear g (.tail _ (.tail _ (.tail _ mem))) ((dataGaps g mem).mono row)
  have most := h.dataOwn.read.1
  dsimp only at most
  -- The objects before and after the next one.
  have beside {x n : Nat} (fits : x + n ≤ 296 * o.count)
      (off : x + n ≤ 296 * o.spent.length ∨ 296 * o.spent.length + 296 ≤ x) :
      ∀ q ∈ F' ++ T, Apart q (o.data + BitVec.ofNat 64 x, n) := fun q hit => by
    have slice : Part (o.data + BitVec.ofNat 64 x, n) o.dataBlock := part_slice fits
    rcases List.mem_append.mp hit with hit | hit
    · exact (view' _ dataMem q hit).mono_right slice
    · rcases parts q hit with part | ⟨⟨s, from_, part⟩, _⟩
      · rcases off with before | behind
        · exact (slice_apart before (by omega)).mono part
        · exact (slice_apart behind (by omega)).symm.mono part
      · exact ((h.over.away s from_ _ (List.mem_append_right _ dataMem)).symm.mono part).mono_right
          slice
  have undoFirst := h.undoFirst
  have undoLast := h.undoLast
  have undoEdge := h.undoEdge
  have some := h.some
  have size : (o.spent ++ [G]).length = o.spent.length + 1 := List.length_append
  refine ⟨?_, ?_, ?_, h.some, h.undoOwn, fun more => ⟨(h.undoLive more).1, lives undoMem (by omega)
    (h.undoLive more).1 (h.undoLive more).2⟩, h.undoNone, by rv_fact, by rv_fact, by rv_fact,
    h.undoFit, ?_, h.dataOwn, ⟨h.dataLive.1,
      lives dataMem (Nat.mul_pos (by decide) h.some) h.dataLive.1
      h.dataLive.2⟩, size.trans_le lt, ?_, ?_, ?_⟩
  · rw [RunOwn.ranges_spent]
    refine h.over.move step same (fun x own out => outside_iff.mpr fun f mem hit => ?_) view
      (fun q hit => ?_) h.mine fun g mem => (new g mem).2.2
    · rcases List.mem_append.mp mem with mem | mem
      · exact outside_iff.mp (grown x own out) f mem hit
      · exact (new f mem).1 x hit out own
    · rcases parts q hit with part | ⟨⟨s, from_, part⟩, _⟩
      · exact ⟨_, List.mem_append_left _ dataMem, part.trans row⟩
      · exact ⟨s, List.mem_append_right _ from_, part⟩
  · rw [RunOwn.ranges_spent]
    exact List.forall_mem_append.mpr ⟨used, fun g mem => (new g mem).2.1⟩
  · rw [RunOwn.ranges_spent]
    exact List.pairwise_append.mpr ⟨h.gaps, spent_gaps outputs, fun g mem q other =>
      ((new q other).1.apart (h.mine g mem) (view' g mem)).symm⟩
  · exact h.undo.through step (taken_part (h.mine _ undoMem) rowsPart)
      (fun q mem => (undoOff q mem).mono_right rowsPart) fun g mem =>
        ownOff g (List.mem_append_left _ mem)
  · refine SpentRows.push (h.data.through step ?_ ?_ fun g mem =>
      ownOff g (List.mem_append_right _ mem)) ?_
    · exact taken_part (h.mine _ dataMem) (.head (Nat.mul_le_mul_left _ h.dataFit))
    · have := beside (x := 0) (n := 296 * o.spent.length) (by omega) (.inl (by omega))
      rwa [BitVec.add_zero] at this
    · rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at outputs
  · intro i small
    dsimp only at small ⊢
    have before : 296 * o.spent.length + 296 = 296 * (o.spent.length + 1) := by omega
    rw [size] at small ⊢
    have fits : 296 * (o.spent.length + 1) + 296 * (o.count - (o.spent.length + 1)) ≤
        296 * o.count := by omega
    have copy := step.copy (taken_part (h.mine _ dataMem) (part_slice fits))
      (beside fits (.inr (by omega))) i small
    refine copy.trans ?_
    have old := h.fresh (296 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc o.data, ← BitVec.ofNat_add,
      before] at old
  · exact h.heights.through step (List.forall_mem_append.mpr ⟨fun f mem => (h.over.away _ (.head _)
      f (List.mem_append_left _ mem)).mono_right heightPart, fun t hit => by
        rcases parts t hit with inside | ⟨_, _, off⟩
        · exact ((h.over.away _ (.head _) _ (List.mem_append_right _ dataMem)).mono
            (inside.trans row)).mono_right heightPart
        · exact off⟩) (view' _ (.head _))

/-- A word among zero bytes is zero. -/
theorem zero_word {a : Word} {n i : Nat} (zeros : Zeros m a n) (le : i + 8 ≤ n) :
    readLE m (a + BitVec.ofNat 64 i) 8 = 0#64 := by
  have byte (j : Nat) (lt : j < 8) : m (a + BitVec.ofNat 64 i + BitVec.ofNat 64 j) = 0 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact zeros (i + j) (by omega)
  apply BitVec.eq_of_getLsbD_eq
  intro j lt
  rw [readLE_bit m _ (by decide : 8 ≤ 8), word, byte _ (by omega)]
  simp

/-- The object of a coinbase stays empty. -/
theorem RunMemory.unspent (h : RunMemory V r K F m coins used F' o len heap)
    (lt : o.spent.length < o.count) :
    RunMemory V r K F m coins used F' { o with spent := o.spent ++ [[]] } len heap := by
  have read (i : Nat) (le : i + 8 ≤ 296) : readLE heap (o.next.1 + BitVec.ofNat 64 i) 8 = 0#64 :=
    zero_word h.fresh (by omega)
  refine h.spent (k := 0) (T := []) lt (Since.refl.beside fun _ => id) .refl .refl h.over.view
    (by simp) (.inl ⟨rfl, read 264 (by decide), ?_, ?_⟩) (by simp)
  · rw [BitVec.add_assoc]
    exact read 272 (by decide)
  · rw [BitVec.add_assoc]
    exact read 280 (by decide)

end BtcLean.Impl.ISA.RV64.Chain
