import BtcLean.Impl.ISA.X86.InterpreterGrowFill

/-!
  # The larger stack after its headers have moved on x86-64

  The loop copies the old headers in front of the new one. The contents
  of all elements stay where they are.

  Checked claims:
  * After the loop the new block has the headers of all old elements and
    of the new one.
  * Only the new block has changed.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat}
  {base start heap : Memory} {fs sp back vec out array a guard : Word}
  {mine : List (Word × Nat)} {k cap : Nat} {g : Nat → Word} {v : State} {rows : List StackRow}
  {bytes : List UInt8}

/-- The blocks of the old stack after the new ones. -/
private theorem old_block {b : Word × Nat} (mem : b ∈ stackBlocks out cap rows) :
    b ∈ scriptBlocks a bytes.length ++ (array, 24 * grown rows.length) ::
      (stackBlocks out cap rows ++ mine) :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))

/-- The new outer block does not overlap the other blocks. -/
private theorem array_apart (h : GrowFilled H S base start fs sp g guard back vec out cap rows bytes
    mine k array a v) : (∀ b ∈ scriptBlocks a bytes.length,
      Apart (array, 24 * grown rows.length) b) ∧
    ∀ b ∈ stackBlocks out cap rows, Apart (array, 24 * grown rows.length) b := by
  obtain ⟨-, right, cross⟩ := List.pairwise_append.mp h.work.apart
  exact ⟨fun b mem => (cross b mem _ List.mem_cons_self).symm,
    fun b mem => (List.pairwise_cons.mp right).1 b (List.mem_append_left _ mem)⟩

/-- All headers are in the new block. -/
theorem GrowFilled.moved (h : GrowFilled H S base start fs sp g guard back vec out cap rows bytes
      mine k array a v) (stack : StackVector v.mem vec out cap rows) (full : rows.length = cap)
    (small : cap ≤ 4000256) (short : bytes.length ≤ 520)
    (move : Relocated (storeLE 8 v.mem (array + word (24 * rows.length) + 8#64)
      (a + word bytes.length)) heap out array rows.length) :
    Changes [(array, 24 * grown rows.length)] v.mem heap ∧
      RowsAt heap array (rows ++ [⟨a, bytes.length, bytes⟩]) := by
  have count : rows.length ≤ 4000256 := full.trans_le small
  have place := place_inside (array := array) _ count
  have own : (array, 24 * grown rows.length) ∈ scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  obtain ⟨apart1, apart2⟩ := array_apart h
  have size : 24 * rows.length ≤ 24 * grown rows.length := by unfold grown; omega
  have one : Changes [(array, 24 * grown rows.length)] v.mem
      (storeLE 8 v.mem (array + word (24 * rows.length) + 8#64) (a + word bytes.length)) :=
    (Changes.store (List.mem_singleton_self (array + word (24 * rows.length), 24)) (off := 8)
      (by decide) rfl _ _).parts (List.forall_mem_singleton.mpr ⟨_, by simp, place⟩)
  have two : Changes [(array, 24 * grown rows.length)] _ heap :=
    (Changes.framed move.1 (List.mem_singleton_self _)).parts
      (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, Part.head size⟩)
  have all := one.trans two
  have ownArray : ∀ q ∈ [(array, 24 * grown rows.length)], H.Owned v.mem q.1 q.2 :=
    List.forall_mem_singleton.mpr (Heap.block_owned (h.work.live _ own))
  have blocks (b : Word × Nat) (mem : b ∈ stackBlocks out cap rows) : H.Owned v.mem b.1 b.2 :=
    Heap.block_owned (h.work.live b (old_block mem))
  have before (o : Nat) (fit : o + 8 ≤ 24) : DisjointRead array (24 * rows.length)
      (array + word (24 * rows.length) + BitVec.ofNat 64 o) 8 := by
    intro i lt
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm array, BitVec.add_sub_cancel, word,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have before0 : DisjointRead array (24 * rows.length) (array + word (24 * rows.length)) 8 := by
    simpa using before 0 (by decide)
  refine ⟨all, RowsAt.snoc (RowsAt.moved (m := storeLE 8 v.mem
    (array + word (24 * rows.length) + 8#64) (a + word bytes.length)) (fun i lt => ?_) move
    fun i lt => ?_) ?_⟩
  · exact stack.kept (.changes one ownArray) blocks
      (List.forall_mem_singleton.mpr (stack.apartFront apart2))
      (List.forall_mem_singleton.mpr fun b mem => apart2 b (List.mem_append_right _ mem)) i lt
  · exact (stack.rows i lt).kept (.changes all ownArray)
      (fun b mem => blocks b (row_block (List.getElem_mem lt) mem))
      (List.forall_mem_singleton.mpr fun b mem => apart2 b (row_block (List.getElem_mem lt) mem))
  have value := Counts.value (n := bytes.length) (by omega)
  have skip0 (x : Word) : readLE (storeLE 8 v.mem (array + word (24 * rows.length) + 8#64) x)
      (array + word (24 * rows.length)) 8 = readLE v.mem (array + word (24 * rows.length)) 8 :=
    StackReads.topSkips _ (by decide)
  have skip16 (x : Word) : readLE (storeLE 8 v.mem (array + word (24 * rows.length) + 8#64) x)
      (array + word (24 * rows.length) + 16#64) 8 =
        readLE v.mem (array + word (24 * rows.length) + 16#64) 8 :=
    StackReads.skip _ _ (by decide)
  have headers := move.1
  refine ⟨(headers _ _ before0).trans ((skip0 _).trans h.first),
    (headers _ _ (before 8 (by decide))).trans
    (StackReads.eight _ _ _), (headers _ _ (before 16 (by decide))).trans
      ((skip16 _).trans h.stop), le_rfl, by dsimp only; omega, h.null, ?_⟩
  · by_cases none : bytes = []
    · subst none
      simp [ShaReply.argument, word]
    refine (all.argument ?_).trans h.data
    rw [value]
    exact Clear.apart (r := (a, bytes.length)) (List.forall_mem_singleton.mpr
      (apart1 _ (by rw [blocks_some (by simpa using none)]; exact List.mem_singleton_self _)))

end BtcLean.Impl.ISA.X86.Interpreter
