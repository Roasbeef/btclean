import BtcLean.Impl.ISA.RV64.Chain.Connect.DisposeState

/-!
# A call of the destructor for the undo data

Checked claims:

* `DisposeSite.header_now`, `DisposeSite.vector_now`: the destructor still finds the coins of an
  entry and the vector after it has returned the blocks of other entries.
* `DisposeSite.gone_apart`: the blocks of the first entries are apart from those of the others.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u w : Nat → Word}
  {cell a d : Word} {room i j n : Nat} {rows : List (Word × List (Coin × Word))}
  {gone : List (Word × Nat)} {m heap out : Memory}

/-- The vector object is at `r 10`. It has the entries `rows` at `a`, and room for `room`
entries. -/
structure DisposeSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (a : Word) (room : Nat) (rows : List (Word × List (Coin × Word)))
    (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code of the destructor. -/
  code : Linked p CoreLinksRV64.image m
  /-- The heap. -/
  cover : lib.Covers (heapLibrary H)
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (disposeStack r)
  /-- It is in use. -/
  taken : H.Owned m (r 2 - 4176#64) 4176
  /-- The object. -/
  object : Shown p.readable 8 (r 10, 24)
  /-- It is in use. -/
  mine : H.Owned m (r 10) 24
  /-- It is not on the stack of the destructor. -/
  gap : Apart (disposeStack r) (r 10, 24)
  /-- The start of the vector. -/
  first : readLE m (r 10) 8 = a
  /-- The end of its entries. -/
  last : readLE m (r 10 + 8#64) 8 = a + BitVec.ofNat 64 (24 * rows.length)
  /-- The end of its block. -/
  edge : readLE m (r 10 + 16#64) 8 = a + BitVec.ofNat 64 (24 * room)
  /-- The entries fit. -/
  fit : rows.length ≤ room
  /-- The program may use the block. -/
  own : Owned p.readable p.writable 8 (a, 24 * room)
  /-- There is a block, or the pointers are null. -/
  live : room = 0 ∧ a = 0#64 ∨ 0 < room ∧ a ≠ 0#64 ∧ H.block m a (24 * room)
  /-- The entries. -/
  entries : UndoRows p H a rows m
  /-- The blocks are apart from each other. -/
  gaps : ((a, 24 * room) :: undoOwn rows).Pairwise Apart
  /-- They are not on the stack, and the object is not in them. -/
  off : ∀ g ∈ (a, 24 * room) :: undoOwn rows, Apart g (disposeStack r) ∧ Apart g (r 10, 24)

/-- The size of the block fits a word. -/
theorem DisposeSite.small (site : DisposeSite p lib H cell r a room rows m) :
    24 * room < 2 ^ 64 := by
  have fits := site.own.read.1
  rcases site.live with ⟨rfl, -⟩ | ⟨-, nonzero, -⟩
  · decide
  · have : a.toNat ≠ 0 := fun eq => nonzero (BitVec.eq_of_toNat_eq eq)
    dsimp only at fits
    omega

/-- The scripts of the coins of an entry. -/
abbrev entryScripts (row : Word × List (Coin × Word)) : List (Word × Nat) :=
  row.2.map fun x => (x.2, x.1.output.scriptPubKey.code.val.length)

/-- The blocks of one more entry. -/
theorem undoOwn_take (lt : i < rows.length) : undoOwn (rows.take (i + 1)) =
    undoOwn (rows.take i) ++
      (rows[i].1, 48 * rows[i].2.length) :: rowBlocks (entryScripts rows[i]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem lt]
  simp only [undoOwn, List.flatMap_append, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, undoRanges, undoBlocks_eq]

/-- The blocks of the first entries are among all blocks. -/
theorem undoOwn_sub {g : Word × Nat} (mem : g ∈ undoOwn (rows.take i)) : g ∈ undoOwn rows := by
  obtain ⟨row, inside, block⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨row, List.mem_of_mem_take inside, block⟩

/-- The blocks of the first entries are apart from those of a later entry. -/
theorem DisposeSite.gone_apart (site : DisposeSite p lib H cell r a room rows m)
    (lt : j < rows.length) (le : i ≤ j) : ∀ g ∈ undoOwn (rows.take i),
      ∀ q ∈ undoRanges rows[j].1 rows[j].2.length rows[j].2, Apart g q := by
  intro g mem q inside
  have gaps := (List.pairwise_cons.mp site.gaps).2
  unfold undoOwn at gaps mem
  rw [← List.take_append_drop i rows, List.flatMap_append] at gaps
  refine (List.pairwise_append.mp gaps).2.2 g mem q (List.mem_flatMap.mpr ⟨rows[j], ?_, inside⟩)
  exact List.mem_iff_getElem.mpr ⟨j - i, by rw [List.length_drop]; omega, by
    rw [List.getElem_drop]
    congr 1
    omega⟩

/-- The blocks of an entry are among all blocks. -/
theorem entry_mem {q : Word × Nat} (lt : j < rows.length)
    (mem : q ∈ undoRanges rows[j].1 rows[j].2.length rows[j].2) : q ∈ undoOwn rows :=
  List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, mem⟩

/-- The header of an entry when the destructor comes to it. -/
theorem DisposeSite.header_now (site : DisposeSite p lib H cell r a room rows m)
    (now : DisposeState p H cell r a rows.length m gone i u heap)
    (sub : ∀ g ∈ gone, g ∈ undoOwn rows) (lt : i < rows.length) :
    UndoHead (a + BitVec.ofNat 64 (24 * i)) rows[i].1 rows[i].2.length rows[i].2.length heap := by
  have fit := site.fit
  rcases site.live with ⟨none, -⟩ | ⟨some, nonzero, live⟩
  · omega
  have part : Part (a + BitVec.ofNat 64 (24 * i), 24) (a, 24 * room) := part_slice (by omega)
  exact (site.entries i lt).1.copied (now.since.kept (taken_part (Heap.block_owned live) part)
    (fun g mem => ((List.pairwise_cons.mp site.gaps).1 g (sub g mem)).symm.mono_right part) (by
      simpa using ((site.off _ (.head _)).1.symm.mono_right part)))

/-- The vector object when the destructor comes to its end. -/
theorem DisposeSite.vector_now (site : DisposeSite p lib H cell r a room rows m)
    (now : DisposeState p H cell r a rows.length m gone i u heap)
    (sub : ∀ g ∈ gone, g ∈ undoOwn rows) :
    readLE heap (r 10) 8 = a ∧ readLE heap (r 10 + 16#64) 8 = a + BitVec.ofNat 64 (24 * room) := by
  have copy : Copy m heap (r 10) (r 10) 24 := now.since.kept site.mine
    (fun g mem => (site.off g (.tail _ (sub g mem))).2) (by simpa using site.gap)
  have first := site.first
  have edge := site.edge
  exact ⟨by rv_fact, by rv_fact⟩

end BtcLean.Impl.ISA.RV64.Chain
