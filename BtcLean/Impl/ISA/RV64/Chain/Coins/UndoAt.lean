import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin

/-!
# The undo data of a transaction in memory

`CTxUndo` holds a vector with the coins that a transaction has spent. The block of the
vector has room for one coin object for each input. The scripts of the coins have their
own blocks, which the coins brought along from the cache.

Checked claims:

* `UndoAt.through`: the coins survive a step of a view that is apart from them.
* `UndoAt.push`: one more coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a b d : Word} {n i k : Nat} {coin : Coin}
  {cs : List (Coin × Word)} {F T : List (Word × Nat)} {R : Memory → Nat → Prop} {m heap : Memory}

/-- The blocks of the scripts. -/
def undoBlocks (cs : List (Coin × Word)) : List (Word × Nat) :=
  cs.flatMap fun c => coinBlock c.2 c.1

/-- All ranges of the undo data outside the vector's header. -/
def undoRanges (b : Word) (n : Nat) (cs : List (Coin × Word)) : List (Word × Nat) :=
  (b, 48 * n) :: undoBlocks cs

/-- The ranges with one more coin. -/
theorem undoRanges_push : undoRanges b n (cs ++ [(coin, d)]) =
    undoRanges b n cs ++ coinBlock d coin := by
  simp [undoRanges, undoBlocks]

/-- The vector header at `a` leads to `i` coins at `b`. Their block has room for `n`. -/
def UndoHead (a b : Word) (n i : Nat) (m : Memory) : Prop :=
  readLE m a 8 = b ∧ readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 (48 * i) ∧
    readLE m (a + 16#64) 8 = b + BitVec.ofNat 64 (48 * n)

/-- The header survives a step that keeps its bytes. -/
theorem UndoHead.copied (h : UndoHead a b n i m) (copy : Copy m heap a a 24) :
    UndoHead a b n i heap := by
  obtain ⟨first, last, limit⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact⟩

/-- An empty vector stays empty. -/
theorem empty_copied (copy : Copy m heap a a 24)
    (empty : readLE m a 8 = 0#64 ∧ readLE m (a + 8#64) 8 = 0#64 ∧ readLE m (a + 16#64) 8 = 0#64) :
    readLE heap a 8 = 0#64 ∧ readLE heap (a + 8#64) 8 = 0#64 ∧ readLE heap
      (a + 16#64) 8 = 0#64 := by
  obtain ⟨first, last, limit⟩ := empty
  exact ⟨by rv_fact, by rv_fact, by rv_fact⟩

/-- The block at `b` has room for `n` coins and holds the coins `cs`, each with the
address of its script. -/
structure UndoAt (p : Permissions) (H : Heap (Data p)) (b : Word) (n : Nat)
    (cs : List (Coin × Word)) (m : Memory) : Prop where
  /-- The coins fit. -/
  fit : cs.length ≤ n
  /-- There is room for a coin. -/
  some : 0 < n
  /-- The block. -/
  live : H.block m b (48 * n)
  /-- It is not at the null address. -/
  nonzero : b ≠ 0#64
  /-- The program may use it. -/
  own : Owned p.readable p.writable 8 (b, 48 * n)
  /-- It does not wrap around the address space. -/
  wrap : b.toNat + 48 * n < 2 ^ 64
  /-- The coins. -/
  rows : ∀ j, ∀ lt : j < cs.length, TempCoin p H (b + BitVec.ofNat 64 (48 * j)) cs[j].1 cs[j].2 m
  /-- The blocks are apart from each other. -/
  gaps : (undoRanges b n cs).Pairwise Apart

/-- The ranges are in use. -/
theorem UndoAt.taken (h : UndoAt p H b n cs m) : ∀ g ∈ undoRanges b n cs, H.Owned m g.1 g.2 := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact Heap.block_owned h.live
  · obtain ⟨c, inside, block⟩ := List.mem_flatMap.mp mem
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem inside
    obtain ⟨long, rfl⟩ := mem_block.mp block
    rcases (h.rows j lt).script.place with ⟨le, -⟩ | ⟨-, -, -, live⟩
    · omega
    · exact Heap.block_owned live

/-- The coins survive a step of a view that is apart from them. The step may change the
part of the block behind the coins. -/
theorem UndoAt.through (h : UndoAt p H b n cs m) (step : Through H R F T k m heap)
    (off : ∀ g ∈ undoRanges b n cs, ∀ f ∈ F, Apart f g)
    (coins : ∀ q ∈ T, Apart q (b, 48 * cs.length))
    (blocks : ∀ g ∈ undoBlocks cs, ∀ q ∈ T, Apart q g) :
    UndoAt p H b n cs heap := by
  obtain ⟨fit, some, live, nonzero, own, wrap, rows, gaps⟩ := h
  refine ⟨fit, some, ?_, nonzero, own, wrap, fun j lt => ?_, gaps⟩
  · refine step.blocks _ _ (by omega) nonzero live (outside_apart (a := b) (n := 48 * n)
      (off _ (.head _)) ?_)
    rw [Hits, BitVec.sub_self]
    change 0 < 48 * n
    omega
  · refine (rows j lt).through step (fun q mem => ?_) fun g mem q inside => ?_
    · rcases List.mem_append.mp mem with mem | mem
      · exact (off _ (.head _) q mem).mono_right (part_slice (by omega))
      · exact (coins q mem).mono_right (part_slice (by omega))
    · have mem : g ∈ undoBlocks cs := List.mem_flatMap.mpr ⟨cs[j], List.getElem_mem lt, mem⟩
      rcases List.mem_append.mp inside with inside | inside
      · exact off g (List.mem_cons_of_mem _ mem) q inside
      · exact blocks g mem q inside

/-- The next coin is behind the others. -/
theorem UndoAt.behind (h : UndoAt p H b n cs m) (lt : cs.length < n) :
    Apart (b + BitVec.ofNat 64 (48 * cs.length), 48) (b, 48 * cs.length) := by
  have wrap := h.wrap
  have := slice_apart (a := b) (o := 0) (k := 48 * cs.length) (q := 48 * cs.length) (j := 48)
    (by omega) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- One more coin. -/
theorem UndoAt.push (h : UndoAt p H b n cs m) (lt : cs.length < n)
    (one : TempCoin p H (b + BitVec.ofNat 64 (48 * cs.length)) coin d m)
    (gap : ∀ g ∈ undoRanges b n cs, ∀ q ∈ coinBlock d coin, Apart g q) :
    UndoAt p H b n (cs ++ [(coin, d)]) m := by
  obtain ⟨fit, some, live, nonzero, own, wrap, rows, gaps⟩ := h
  refine ⟨by simp; omega, some, live, nonzero, own, wrap, fun j small => ?_, ?_⟩
  · rcases Nat.lt_or_ge j cs.length with less | more
    · rw [List.getElem_append_left less]
      exact rows j less
    · obtain rfl : j = cs.length := by simp at small; omega
      simpa using one
  · rw [undoRanges_push, List.pairwise_append]
    refine ⟨gaps, ?_, gap⟩
    unfold coinBlock scriptBlock
    split <;> simp

end BtcLean.Impl.ISA.RV64.Chain
