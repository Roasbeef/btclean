import BtcLean.Impl.ISA.X86.InterpreterGrowMoved
import BtcLean.Impl.ISA.X86.InterpreterInner

/-!
  # The script stack in a larger block on x86-64

  A function that finds the outer block full writes all headers to a larger
  temporary block. Then it releases the old block and changes the header of
  the stack.

  Checked claims:
  * The larger block has the headers of all old elements and of the new one.
  * After the release and the change of the header, the larger block is the
    outer block of the stack.
  * Slots of the frame keep their values during steps that miss them.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out array a : Word} {E : EvalCall}
  {mine temp rs os : List (Word × Nat)} {k j n c room cap cap' : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {z : Word × Nat}

/-- The range is not in the slot `z` of the frame, because it is another slot,
lies outside the shared stack or belongs to the header of the script stack. -/
def Beside (E : EvalCall) (S z r : Word × Nat) : Prop :=
  Apart r S ∨ Part r (E.vec, 24) ∨ ∃ q, r = (E.sp + q.1, q.2) ∧ SlotsApart q z

/-- Other slots are beside it. -/
theorem beside_spots (gap : ∀ q ∈ os, SlotsApart q z) : ∀ r ∈ spots E.sp os, Beside E S z r := by
  intro r mem
  obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
  exact .inr (.inr ⟨q, rfl, gap q own⟩)

/-- A slot keeps its value during steps beside it. -/
theorem Stage.slotRead (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (keep : H.Keeps rs m heap) (fit : (z.1 + 65760#64).toNat + z.2 ≤ 67616)
    (gap : ∀ r ∈ rs, Beside E S z r) :
    readLE heap (E.sp + z.1) z.2 = readLE m (E.sp + z.1) z.2 := by
  have slot := fixed.frame.slot z.1 z.2 fit
  refine keep.read (h.work.owned (r := (E.sp + z.1, z.2)) ⟨S, List.mem_cons_self, slot⟩)
    (Clear.apart (r := (E.sp + z.1, z.2)) fun r mem => ?_)
  rcases gap r mem with away | part | ⟨q, rfl, sep⟩
  · exact away.mono_right slot
  · exact ((fixed.apart.mono (E.slot z.1 z.2 fit)).mono_right part).symm
  · exact sep.spots

/-- The headers have moved to the larger block. -/
theorem Stage.headersMoved (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows
      ((array, 24 * cap') :: (scriptBlocks a c ++ temp)))
    (some : rows.length < cap') (small : cap' ≤ 8000512)
    (move : Relocated m heap out array rows.length)
    (first : readLE m (array + word (24 * rows.length)) 8 = a)
    (end_ : readLE m (array + word (24 * rows.length) + 8#64) 8 = a + word bytes.length)
    (stop : readLE m (array + word (24 * rows.length) + 16#64) 8 = a + word c)
    (data : ShaReply.argument m a (word bytes.length) = bytes) (fits : bytes.length ≤ c)
    (large : c ≤ 4000000) (null : c = 0 ↔ a = 0) :
    Changes [(array, 24 * cap')] m heap ∧ RowsAt heap array (rows ++ [⟨a, c, bytes⟩]) ∧
      Stage H S base start E mine k heap n old room last out cap rows
        ((array, 24 * cap') :: (scriptBlocks a c ++ temp)) := by
  have all : Changes [(array, 24 * cap')] m heap :=
    (Changes.framed move.1 (List.mem_singleton_self _)).parts
      (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, Part.head (by omega)⟩)
  have after := h.fill (os := []) fixed all (by simp) (by simp)
  have before (o : Nat) (fit : o + 8 ≤ 24) : DisjointRead array (24 * rows.length)
      (array + word (24 * rows.length) + BitVec.ofNat 64 o) 8 := by
    intro i lt
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm array, BitVec.add_sub_cancel, word,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have before0 : DisjointRead array (24 * rows.length) (array + word (24 * rows.length)) 8 := by
    simpa using before 0 (by decide)
  refine ⟨all, RowsAt.snoc (RowsAt.moved h.stack.rows move fun i lt => (after.stack.rows i lt).data)
    ⟨(move.1 _ _ before0).trans first, (move.1 _ _ (before 8 (by decide))).trans end_,
      (move.1 _ _ (before 16 (by decide))).trans stop, fits, large, null, ?_⟩, after⟩
  by_cases none : c = 0
  · obtain rfl : bytes = [] := List.length_eq_zero_iff.mp (by omega)
    simp [ShaReply.argument, word]
  refine (all.argument ?_).trans data
  rw [Counts.value (by dsimp only; omega)]
  refine Clear.apart (r := (a, bytes.length)) (List.forall_mem_singleton.mpr ?_)
  have order := (h.work.sub (rest := (array, 24 * cap') :: scriptBlocks a c) (by
    refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    simp only [stageBlocks]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    exact (List.sublist_append_left _ _).cons_cons _)).apart
  refine ((List.pairwise_cons.mp order).1 (a, c) ?_).mono_right (Part.head fits)
  simp [blocks_some none]

/-- The larger block becomes the outer block. The old one is gone. -/
theorem Stage.rehoused (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine j m n old room last out cap rows
      ((array, 24 * cap') :: (scriptBlocks a c ++ temp)))
    (headers : RowsAt m array (rows ++ [⟨a, c, bytes⟩])) (some : rows.length < cap')
    (small : cap' ≤ 8000512) (nonnull : array ≠ 0) (short : bytes.length ≤ 520)
    (keep : H.Keeps ((E.vec, 24) :: (scriptBlocks out (24 * cap) ++ spots E.sp os)) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (work : HeapWork H S base heap (stackBlocks array cap' (rows ++ [⟨a, c, bytes⟩]) ++
      (scriptBlocks old room ++ (temp ++ mine))) k)
    (first : readLE heap E.vec 8 = array)
    (end_ : readLE heap (E.vec + 8#64) 8 = array + word (24 * (rows.length + 1)))
    (stop : readLE heap (E.vec + 16#64) 8 = array + word (24 * cap')) :
    Stage H S base start E mine k heap n old room last array cap' (rows ++ [⟨a, c, bytes⟩])
      temp := by
  have size : 24 * cap' ≠ 0 := by omega
  have low := E.slots fit
  have outer (b : Word × Nat) (mem : b ∈ scriptBlocks out (24 * cap)) :
      b ∈ stageBlocks old room out cap rows ((array, 24 * cap') :: (scriptBlocks a c ++ temp)) := by
    simp [stageBlocks, stackBlocks, mem]
  have away := (h.away fixed.inside).2
  have slots : ∀ r ∈ (E.vec, 24) :: (scriptBlocks out (24 * cap) ++ spots E.sp os),
      ∀ z ∈ spots E.sp stageSlots, Apart r z := by
    intro r mem z mem'
    have part := E.slots stageSlots_fit z mem'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fixed.apart.mono part).symm
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.work.away r (List.mem_append_left _ (outer r mem))).mono_right
        (part.trans fixed.frame.inside)
    · exact spots_apart gap r mem z mem'
  -- the old outer block is apart from every other block
  have others (r : Word × Nat) (mem : r ∈ scriptBlocks out (24 * cap)) (b : Word × Nat)
      (own : b ∈ scriptBlocks old room ++
        (array, 24 * cap') :: rowBlocks (rows ++ [⟨a, c, bytes⟩])) : Apart r b := by
    have order : (stageBlocks old room out cap rows ((array, 24 * cap') :: (scriptBlocks a c ++
        temp)) ++ mine).Perm (scriptBlocks out (24 * cap) ++ ((scriptBlocks old room ++
          (array, 24 * cap') :: rowBlocks (rows ++ [⟨a, c, bytes⟩])) ++ (temp ++ mine))) := by
      simp only [stageBlocks, stackBlocks, rowBlocks_snoc, StackRow.blocks, List.append_assoc,
        List.cons_append]
      refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
      refine List.Perm.append_left _ ?_
      exact List.perm_middle
    exact (List.pairwise_append.mp (h.work.perm order).apart).2.2 r mem b
      (List.mem_append_left _ own)
  have clear (b : Word × Nat)
      (own : b ∈ scriptBlocks old room ++
        (array, 24 * cap') :: rowBlocks (rows ++ [⟨a, c, bytes⟩]))
      (owned : b ∈ stageBlocks old room out cap rows
        ((array, 24 * cap') :: (scriptBlocks a c ++ temp))) :
      H.Owned m b.1 b.2 ∧ ∀ r ∈ (E.vec, 24) :: (scriptBlocks out (24 * cap) ++ spots E.sp os),
        Apart r b := by
    refine ⟨Heap.block_owned (h.work.live b (List.mem_append_left _ owned)), fun r mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact away b owned
    rcases List.mem_append.mp mem with mem | mem
    · exact others r mem b own
    · exact (h.away ((low r mem).trans fixed.frame.inside)).2 b owned
  have listed (b : Word × Nat) (mem : b ∈ rowBlocks (rows ++ [⟨a, c, bytes⟩])) :
      b ∈ stageBlocks old room out cap rows ((array, 24 * cap') :: (scriptBlocks a c ++ temp)) := by
    rw [rowBlocks_snoc] at mem
    rcases List.mem_append.mp mem with mem | mem
    · simp [stageBlocks, stackBlocks, mem]
    · have mem : b ∈ scriptBlocks a c := mem
      simp [stageBlocks, mem]
  obtain ⟨cells, count, payload⟩ := h.locals fixed keep
    (fun r mem z mem' => slots r mem z (List.mem_cons_of_mem _ mem'))
    ((keep.read (h.work.owned (r := (E.sp + 112#64, 4))
      ⟨S, List.mem_cons_self, fixed.frame.slot 112#64 4 (by decide)⟩)
      (Clear.apart (r := (E.sp + 112#64, 4)) fun r mem => slots r mem _
        (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))).trans
      (h.cells (112#64, 4, E.closed) (by simp [EvalCall.cells])))
    (fun r mem b mem' => (clear b (List.mem_append_left _ mem')
      (List.mem_append_left _ mem')).2 r mem)
  have block := clear (array, 24 * cap') (by simp) (by simp [stageBlocks])
  have rows' := headers.keeps keep (size := 24 * cap')
    (by simp only [List.length_append, List.length_singleton]; omega) (by omega) block.1 block.2
    (fun b mem => (clear b (by simp [mem]) (listed b mem)).1)
    fun r mem b mem' => (clear b (by simp [mem']) (listed b mem')).2 r mem
  obtain ⟨news, before, own⟩ := h.trail
  refine ⟨cells, count, payload, ⟨first, by simpa using end_, stop, by simpa using some, small,
    ⟨fun eq => by omega, fun eq => absurd eq nonnull⟩, rows'⟩, ?_, work.perm ?_, news,
    before.next keep ?_, ?_⟩
  · intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.short r mem
    · exact List.mem_singleton.mp mem ▸ short
  · simp only [stageBlocks, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  · intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp [EvalCall.ranges], .refl⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨r, List.mem_append_right _ (own r (outer r mem)), .refl⟩
    · exact ⟨E.range, by simp [EvalCall.ranges], low r mem⟩
  · intro b mem
    simp only [stageBlocks, stackBlocks, blocks_some size, List.mem_append, List.mem_singleton]
      at mem
    rcases mem with mem | (rfl | mem) | mem
    · exact own b (List.mem_append_left _ mem)
    · exact own _ (by simp [stageBlocks])
    · exact own b (listed b mem)
    · exact own b (by simp [stageBlocks, mem])

end BtcLean.Impl.ISA.X86.Interpreter
