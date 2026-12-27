import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt
import BtcLean.Impl.ISA.RV64.Chain.Connect.UndoRows
import BtcLean.Impl.ISA.RV64.Chain.SinceGone

/-!
# Rows of objects with scripts, for the code that returns their blocks

Coins and outputs have the same layout up to the end of the script. A script with more than 28 bytes
has a block of its own. The code that returns the blocks reads only the size and the address.

Checked claims:

* `row_next`: the address of the next object, and the test for the last one.
* `UndoAt.scripts`, `OutputsAt.scripts`: the coins of the undo data and the outputs of the script
  data are such rows.
* `rowBlocks_apart`: the blocks of the first scripts are apart from the next one.
* `ScriptHeld.size_now`, `ScriptHeld.block_now`: the code still finds the size and the block of a
  script after it has returned other blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a b d : Word} {c n s : Nat}
  {rows : List (Word × Nat)} {gone S : List (Word × Nat)} {m heap : Memory}

/-- The next of `k` objects at `b`, one every `s` bytes, and the test for the last one. -/
theorem row_next {j k : Nat} (some : 0 < s) (wrap : s * k < 2 ^ 64) (more : j < k) :
    b + BitVec.ofNat 64 (s * j) + BitVec.ofNat 64 s = b + BitVec.ofNat 64 (s * (j + 1)) ∧
      (b + BitVec.ofNat 64 (s * k) = b + BitVec.ofNat 64 (s * (j + 1)) ↔ j + 1 = k) := by
  refine ⟨by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ], fun same => ?_, ?_⟩
  · have le : s * (j + 1) ≤ s * k := Nat.mul_le_mul_left s more
    have eq := congrArg BitVec.toNat (add_left_cancel same)
    rw [toNat_small (a := s * k) (by omega), toNat_small (a := s * (j + 1)) (by omega)] at eq
    exact (Nat.eq_of_mul_eq_mul_left some eq).symm
  · rintro rfl
    rfl

/-- The script object at `a` has `n` bytes. If they are in a block, it is at `d`. -/
structure ScriptHeld (H : Heap (Data p)) (a d : Word) (n : Nat) (m : Memory) : Prop where
  /-- The object is in use. -/
  taken : H.Owned m a 32
  /-- The size, plus 29 for contents in a block. -/
  size : readLE m (a + 28#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29)
  /-- The size fits the word. -/
  small : n + 29 < 2 ^ 32
  /-- The block. -/
  place : 28 < n → readLE m a 8 = d ∧ d ≠ 0#64 ∧ H.block m d n

/-- The objects at `b`, one every `s` bytes, have scripts at these places and with these sizes. -/
def ScriptRow (H : Heap (Data p)) (b : Word) (s : Nat) (rows : List (Word × Nat)) (m : Memory) :
    Prop :=
  ∀ j, ∀ lt : j < rows.length, ScriptHeld H (b + BitVec.ofNat 64 (s * j + 8)) rows[j].1 rows[j].2 m

/-- The blocks of the scripts. -/
def rowBlocks (rows : List (Word × Nat)) : List (Word × Nat) :=
  rows.flatMap fun row => scriptBlock row.1 row.2

/-- The block of one of them. -/
theorem mem_rowBlocks {g : Word × Nat} (mem : g ∈ rowBlocks rows) :
    ∃ j, ∃ lt : j < rows.length, 28 < rows[j].2 ∧ g = (rows[j].1, rows[j].2) := by
  obtain ⟨row, inside, block⟩ := List.mem_flatMap.mp mem
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem inside
  exact ⟨j, lt, mem_block.mp block⟩

/-- The blocks are not empty. -/
theorem rowBlocks_some : ∀ g ∈ rowBlocks rows, 0 < g.2 := fun g mem => by
  obtain ⟨j, lt, long, rfl⟩ := mem_rowBlocks mem
  exact Nat.lt_trans (by decide) long

/-- One more script. -/
theorem rowBlocks_take {j : Nat} (lt : j < rows.length) :
    rowBlocks (rows.take (j + 1)) = rowBlocks (rows.take j) ++ scriptBlock rows[j].1 rows[j].2 := by
  rw [List.take_add_one, List.getElem?_eq_getElem lt]
  simp only [rowBlocks, List.flatMap_append, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-- The blocks of the first scripts are apart from the row and from the next block. -/
theorem rowBlocks_apart {q : Word × Nat} {j : Nat} (gaps : (q :: rowBlocks rows).Pairwise Apart)
    (lt : j < rows.length) : ∀ g ∈ rowBlocks (rows.take j),
      Apart g q ∧ ∀ x ∈ scriptBlock rows[j].1 rows[j].2, Apart g x := by
  intro g mem
  obtain ⟨head, tail⟩ := List.pairwise_cons.mp gaps
  have split : rowBlocks rows = rowBlocks (rows.take j) ++ rowBlocks (rows.drop j) := by
    unfold rowBlocks
    rw [← List.flatMap_append, List.take_append_drop]
  rw [split] at head tail
  refine ⟨(head g (List.mem_append_left _ mem)).symm, fun x inside =>
    (List.pairwise_append.mp tail).2.2 g mem x (List.mem_flatMap.mpr ⟨rows[j], ?_, inside⟩)⟩
  exact List.mem_iff_getElem.mpr ⟨0, by rw [List.length_drop]; omega, by
    rw [List.getElem_drop]
    rfl⟩

/-- A script object in a row. The size word has 32 bits, and a block with nearly all addresses would
leave no room for the row. -/
theorem TempScript.held {bytes : List UInt8} (h : TempScript p H a bytes d m)
    (taken : H.Owned m a 32) (row : 32 ≤ n)
    (off : ∀ g ∈ scriptBlock d bytes.length, Apart (b, n) g)
    (valid : ∀ g ∈ scriptBlock d bytes.length, g.1 ≠ 0#64) : ScriptHeld H a d bytes.length m := by
  refine ⟨taken, h.size, ?_, fun long => ?_⟩
  · rcases Nat.lt_or_ge 28 bytes.length with long | short
    · have apart := off _ (mem_block.mpr ⟨long, rfl⟩)
      have size := h.size
      have wrap := h.wrap
      have low : readLE m (a + 28#64) 4 < 0x100000000#64 := by
        simp only [readLE]
        bv_decide
      rw [ite_eq_right (by omega)] at size
      rw [size, BitVec.lt_def, BitVec.toNat_ofNat] at low
      have one := apart b (by rw [Hits, BitVec.sub_self]; exact Nat.lt_of_lt_of_le (by decide) row)
      have two := apart (b + 30#64) (by
        rw [Hits, show b + 30#64 - b = 30#64 by bv_omega]
        exact Nat.lt_of_lt_of_le (by decide) row)
      unfold Hits at one two
      bv_omega
    · omega
  · rcases h.place with ⟨short, -⟩ | ⟨-, ptr, -, live⟩
    · omega
    · exact ⟨ptr, valid _ (mem_block.mpr ⟨long, rfl⟩), live⟩

/-- The size of a script after the code has returned other blocks. -/
theorem ScriptHeld.size_now (h : ScriptHeld H a d n m) (step : Since H gone S c m heap)
    (off : ∀ g ∈ gone, Apart g (a, 32)) (gap : ∀ q ∈ S, Apart q (a, 32)) :
    readLE heap (a + 28#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29) := by
  have copy := step.kept h.taken off gap
  have size := h.size
  rv_fact

/-- The block of a script after the code has returned other blocks. -/
theorem ScriptHeld.block_now (h : ScriptHeld H a d n m) (step : Since H gone S c m heap)
    (long : 28 < n) (off : ∀ g ∈ gone, Apart g (a, 32)) (gap : ∀ q ∈ S, Apart q (a, 32))
    (others : ∀ g ∈ gone, Apart g (d, n)) (sizes : ∀ g ∈ gone, 0 < g.2) :
    readLE heap a 8 = d ∧ d ≠ 0#64 ∧ H.block heap d n := by
  have copy := step.kept h.taken off gap
  obtain ⟨ptr, nonzero, live⟩ := h.place long
  exact ⟨by rv_fact, nonzero, step.still (by omega) nonzero live others sizes⟩

/-- The scripts of the coins in the undo data. -/
theorem UndoAt.scripts {cs : List (Coin × Word)} (h : UndoAt p H b n cs m) :
    ScriptRow H b 48 (cs.map fun x => (x.2, x.1.output.scriptPubKey.code.val.length)) m := by
  intro j lt
  rw [List.length_map] at lt
  simp only [List.getElem_map]
  have coin := h.rows j lt
  have place : b + BitVec.ofNat 64 (48 * j) + 8#64 = b + BitVec.ofNat 64 (48 * j + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  exact place ▸ coin.script.held (b := b) (n := 48 * n) (taken_part coin.taken (by region)) (by
    have := h.some
    omega) (fun g mem => List.rel_of_pairwise_cons h.gaps (List.mem_flatMap.mpr
      ⟨_, List.getElem_mem lt, mem⟩)) coin.valid

/-- The scripts of the outputs in the data for the script checks. -/
theorem OutputsAt.scripts {outs : List (List UInt8 × Word)} (h : OutputsAt p H b outs m) :
    ScriptRow H b 40 (outs.map fun x => (x.2, x.1.length)) m := by
  intro j lt
  rw [List.length_map] at lt
  simp only [List.getElem_map]
  have mem := List.getElem_mem lt
  exact (h.rows j lt).held (taken_part (Heap.block_owned h.live) (part_slice (by omega)))
    (Nat.le_trans (by decide) (Nat.mul_le_mul_left 40 h.some)) (fun g inside =>
      List.rel_of_pairwise_cons h.gaps (List.mem_flatMap.mpr ⟨_, mem, inside⟩)) (h.valid _ mem)

/-- Their blocks. -/
theorem undoBlocks_eq {cs : List (Coin × Word)} : undoBlocks cs =
    rowBlocks (cs.map fun x => (x.2, x.1.output.scriptPubKey.code.val.length)) := by
  simp only [undoBlocks, rowBlocks, coinBlock, List.flatMap_map]

end BtcLean.Impl.ISA.RV64.Chain
