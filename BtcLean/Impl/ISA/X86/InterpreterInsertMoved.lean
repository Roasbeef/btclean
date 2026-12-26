import BtcLean.Impl.ISA.X86.InterpreterInsertFill
import BtcLean.Impl.ISA.X86.InterpreterRetop

/-!
  # The larger stack after both loops of an insertion on x86-64

  The first loop copies the headers below the new one, and the second loop
  copies the headers above it. The contents of all elements stay where they
  are.

  Checked claims:
  * After the loops the new block has the headers of all old elements and
    of the new one in the right order.
  * Only the new block has changed.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {P : InsertPlan} {S : Word × Nat}
  {base start heap : Memory} {fs sp vec out array a : Word}
  {mine : List (Word × Nat)} {i k cap : Nat} {v : State} {rows : List StackRow}
  {bytes : List UInt8}

/-- All headers are in the new block. -/
theorem InsertFilled.moved (h : InsertFilled H P S base start fs sp rows.length i bytes
      (stackBlocks out cap rows ++ mine) k array a v)
    (stack : StackVector v.mem vec out cap rows) (le : i ≤ rows.length)
    (full : rows.length = cap) (small : cap ≤ 4000256) (short : bytes.length ≤ 520)
    (move : Parted (storeLE 8 v.mem (array + word (24 * i) + 8#64) (a + word bytes.length)) heap
      out array i rows.length) :
    Changes [(array, 24 * grown rows.length)] v.mem heap ∧
      RowsAt heap array (insertRow rows i ⟨a, bytes.length, bytes⟩) := by
  have count : rows.length ≤ 4000256 := full.trans_le small
  have size : rows.length + 1 ≤ grown rows.length := by unfold grown; omega
  have big : grown rows.length ≤ 8000512 := by unfold grown; omega
  have inner (j n : Nat) (fit : j + n ≤ grown rows.length) :
      Part (array + word (24 * j), 24 * n) (array, 24 * grown rows.length) := by
    refine Part.at_ (s := (array, 24 * grown rows.length)) (word (24 * j)) (24 * n) ?_
    rw [Counts.value (by omega)]
    dsimp only
    omega
  have inner0 (n : Nat) (fit : n ≤ grown rows.length) :
      Part (array, 24 * n) (array, 24 * grown rows.length) := Part.head (by omega)
  have own : (array, 24 * grown rows.length) ∈ scriptBlocks a bytes.length ++
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  obtain ⟨apart1, apart2⟩ : (∀ b ∈ scriptBlocks a bytes.length,
      Apart (array, 24 * grown rows.length) b) ∧
      ∀ b ∈ stackBlocks out cap rows, Apart (array, 24 * grown rows.length) b := by
    obtain ⟨-, right, cross⟩ := List.pairwise_append.mp h.work.apart
    exact ⟨fun b mem => (cross b mem _ List.mem_cons_self).symm,
      fun b mem => (List.pairwise_cons.mp right).1 b (List.mem_append_left _ mem)⟩
  have ownArray : H.Owned v.mem array (24 * grown rows.length) :=
    Heap.block_owned (h.work.live _ own)
  have blocks (b : Word × Nat) (mem : b ∈ stackBlocks out cap rows) : H.Owned v.mem b.1 b.2 :=
    Heap.block_owned (h.work.live b
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))))
  -- the old headers and contents survive every change of the new block
  have old {next : Memory} (keep : Changes [(array, 24 * grown rows.length)] v.mem next) :
      RowsAt next out rows := stack.kept (.changes keep (List.forall_mem_singleton.mpr ownArray))
    blocks (List.forall_mem_singleton.mpr (stack.apartFront apart2))
    (List.forall_mem_singleton.mpr fun b mem => apart2 b (List.mem_append_right _ mem))
  obtain ⟨mid, first, second⟩ := move
  have one : Changes [(array, 24 * grown rows.length)] v.mem
      (storeLE 8 v.mem (array + word (24 * i) + 8#64) (a + word bytes.length)) :=
    (Changes.store (List.mem_singleton_self (array + word (24 * i), 24)) (off := 8)
      (by decide) rfl _ _).parts (List.forall_mem_singleton.mpr
        ⟨_, by simp, middle_inside le count⟩)
  have step1 : Changes [(array, 24 * i)] _ mid := .framed first.1 (List.mem_singleton_self _)
  have step2 : Changes [(array + word (24 * (i + 1)), 24 * (rows.length - i))] mid heap :=
    .framed second.1 (List.mem_singleton_self _)
  have two := one.trans (step1.parts (List.forall_mem_singleton.mpr
    ⟨_, List.mem_singleton_self _, inner0 i (by omega)⟩))
  have three := two.trans (step2.parts (List.forall_mem_singleton.mpr
    ⟨_, List.mem_singleton_self _, inner (i + 1) _ (by omega)⟩))
  have ownMid (r : Word × Nat) (part : Part r (array, 24 * grown rows.length)) :
      H.Owned mid r.1 r.2 := by
    have := h.work.changes two (List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_of_mem _ own, .refl⟩)
    exact this.owned ⟨_, List.mem_cons_of_mem _ own, part⟩
  have blocksMid (b : Word × Nat) (mem : b ∈ stackBlocks out cap rows) :
      H.Owned mid b.1 b.2 := by
    have := h.work.changes two (List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_of_mem _ own, .refl⟩)
    exact this.owned ⟨b, List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ mem))), .refl⟩
  have len : (rows.take i).length = i := by rw [List.length_take]; omega
  have take (j : Nat) (lt : j < (rows.take i).length) : (rows.take i)[j] ∈ rows :=
    List.mem_of_mem_take (List.getElem_mem lt)
  -- the headers below the place
  have front : RowsAt mid array (rows.take i) := by
    refine RowsAt.moved ((old one).front i) (len.symm ▸ first) fun j lt => ?_
    rw [List.getElem_take]
    exact (old two j (by omega)).data
  have front' : RowsAt heap array (rows.take i) := fun j lt => by
    have lt' : j < i := len ▸ lt
    have places := headers_apart (out := array) (a := 1) (b := rows.length - i) (i := j)
      (j := i + 1) big (by omega) (by omega)
    refine (front j lt).keeps (.changes step2 (List.forall_mem_singleton.mpr
      (ownMid _ (inner (i + 1) _ (by omega))))) (ownMid (_, 24) (inner j 1 (by omega)))
      (fun b mem => blocksMid b (row_block (take j lt) mem))
      (List.forall_mem_singleton.mpr places.symm) (List.forall_mem_singleton.mpr fun b mem => ?_)
    exact (apart2 b (row_block (take j lt) mem)).mono (inner (i + 1) _ (by omega))
  -- the headers above it
  have behind : RowsAt heap (array + word (24 * (i + 1))) (rows.drop i) := by
    refine RowsAt.moved ((old two).behind i) (by rwa [List.length_drop]) fun j lt => ?_
    rw [List.getElem_drop]
    exact (old three (i + j) (by rw [List.length_drop] at lt; omega)).data
  -- the new header
  have field (o : Nat) (fit : o + 8 ≤ 24) (m1 : Memory)
      (from_ : readLE (storeLE 8 v.mem (array + word (24 * i) + 8#64) (a + word bytes.length))
        (array + word (24 * i) + BitVec.ofNat 64 o) 8 = readLE m1
          (array + word (24 * i) + BitVec.ofNat 64 o) 8) :
      readLE heap (array + word (24 * i) + BitVec.ofNat 64 o) 8 =
        readLE m1 (array + word (24 * i) + BitVec.ofNat 64 o) 8 := by
    have low := (headers_apart (out := array) (a := i) (b := 1) (i := 0) (j := i) big (by omega)
      (by omega)).reads.field o 8 fit
    have high := (headers_apart (out := array) (a := 1) (b := rows.length - i) (i := i)
      (j := i + 1) big (by omega) (by omega)).symm.reads.field o 8 fit
    have zero : array + word (24 * 0) = array := BitVec.add_zero _
    rw [zero] at low
    exact (second.1 _ _ high).trans ((first.1 _ _ low).trans from_)
  have value := Counts.value (n := bytes.length) (by omega)
  have f0 := field 0 (by decide) v.mem (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact StackReads.topSkips _ (by decide))
  have f8 := field 8 (by decide) _ rfl
  have f16 := field 16 (by decide) v.mem (StackReads.skip _ _ (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at f0
  refine ⟨three, RowsAt.insert le front' ⟨f0.trans h.first, f8.trans (StackReads.eight _ _ _),
    f16.trans h.stop, le_rfl, by dsimp only; omega, h.null, ?_⟩ behind⟩
  by_cases none : bytes = []
  · subst none
    simp [ShaReply.argument, word]
  refine (three.argument ?_).trans h.data
  rw [value]
  exact Clear.apart (r := (a, bytes.length)) (List.forall_mem_singleton.mpr
    (apart1 _ (by rw [blocks_some (by simpa using none)]; exact List.mem_singleton_self _)))

end BtcLean.Impl.ISA.X86.Interpreter
