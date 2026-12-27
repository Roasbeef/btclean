import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.RV64.Decode.ScriptLinks

/-!
  # The transaction behind the copy loops

  Checked claims:

  * `rows_all`: a property of all elements gives an array.
  * `Moved.item`: a slice into the new array is a byte string.
  * `TxRead.made`: the structure in memory is the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open BtcLean.Serialize
open Go

variable {G : Program} {S : Given} {r : Nat → Word} {A P B O Z : Word} {ins : List TxIn}
  {wits : List WitnessStack} {outs : List TxOut} {ps qs D : Nat → Word} {Q : Nat → Nat → Word}
  {M heap : Memory} {t : Arena} {W K : List (Word × Nat)} {j T o : Nat}
  {c : Word × List UInt8} {tx : Tx}

/-- A property of all elements gives an array. -/
theorem rows_all {α : Type} {stride : Nat} {R : Word → α → Prop} {a : Word} {xs : List α}
    (h : ∀ i, ∀ lt : i < xs.length, Shown G.p.readable 8 (a + BitVec.ofNat 64 (stride * i), stride)
      ∧ Within S.I (a + BitVec.ofNat 64 (stride * i), stride) ∧
      R (a + BitVec.ofNat 64 (stride * i)) xs[i]) : Rows G S stride R a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs next =>
    have first := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at first
    refine ⟨first.1, first.2.1, first.2.2, next fun i lt => ?_⟩
    have := h (i + 1) (Nat.succ_lt_succ lt)
    rwa [Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- A slice into the new array is a byte string. -/
theorem Moved.item (h : Moved heap Z o c) (fit : o + c.2.length ≤ T) (small : T < 2 ^ 32)
    (array : Shown G.p.readable 1 (Z, T)) (start : S.start = heap) (own : Within S.I (Z, T)) :
    ItemAt G S c.1 c.2 := by
  subst start
  refine ⟨⟨h.len, by omega, _, h.cap, le_rfl, by omega⟩, ?_⟩
  unfold Given.data
  rw [h.ptr]
  split
  · next empty =>
    have none (permit : Word → Prop) : Span permit Z c.2.length :=
      ⟨by omega, fun i lt => by omega⟩
    exact ⟨⟨Nat.mod_one _, none _⟩, fun x hit => by unfold Hits at hit; omega, fun j lt => by omega⟩
  · exact ⟨⟨Nat.mod_one _, array.read.field _ _ fit⟩, fun x hit =>
      own x (RV64.Chain.part_slice fit x hit), h.bytes⟩

/-- The facts about the memory `heap` behind the copy loops. The scripts have their places in
the new array, and all other parts of the transaction are as in the memory `M`. -/
structure Behind (G : Program) (S : Given) (r : Nat → Word) (A P B O Z : Word) (T : Nat)
    (D : Nat → Word) (ins : List TxIn) (wits : List WitnessStack) (outs : List TxOut)
    (W : List (Word × Nat)) (M heap : Memory) : Prop where
  /-- The other parts are kept. -/
  other : Outside (txRows A P B O D ins wits outs W) (InCells (txCells A B D ins wits outs)) M heap
  /-- The structure is kept. -/
  msg : Same (r 10, 64) M heap
  /-- The scripts have their places. -/
  moved : ∀ c ∈ txCells A B D ins wits outs, ∃ o, o + c.2.length ≤ T ∧ Moved heap Z o c
  /-- The array is not large. -/
  small : T < 2 ^ 32
  /-- The program can read it. -/
  array : Shown G.p.readable 1 (Z, T)
  /-- The memory is the start of the next call. -/
  start : S.start = heap
  /-- The next call does not change the ranges. -/
  own : ∀ q ∈ (r 10, 64) :: (Z, T) :: txRows A P B O D ins wits outs W, Within S.I q
  /-- The ranges do not meet. -/
  apart : ArraysApart A P B O D wits ins.length outs.length

/-- A part of the transaction without scripts is as before. -/
theorem Behind.keep {q : Word × Nat} (h : Behind G S r A P B O Z T D ins wits outs W M heap)
    (sub : Inside [q] (txRows A P B O D ins wits outs W))
    (far : ∀ c ∈ txCells A B D ins wits outs, Apart q (c.1, 24)) : Same q M heap :=
  h.other.same sub fun x hit => by
    rintro ⟨c, mem, bad⟩
    exact far c mem x hit bad

/-- A script is a byte string. -/
theorem Behind.item (h : Behind G S r A P B O Z T D ins wits outs W M heap)
    (mem : c ∈ txCells A B D ins wits outs) : ItemAt G S c.1 c.2 := by
  obtain ⟨o, fit, moved⟩ := h.moved c mem
  exact moved.item fit h.small h.array h.start (h.own _ (.tail _ (.head _)))

/-- A part of a range of the transaction does not change. -/
theorem Behind.within {a : Word} {N o n : Nat}
    (h : Behind G S r A P B O Z T D ins wits outs W M heap)
    (mem : (a, N) ∈ txRows A P B O D ins wits outs W) (fit : o + n ≤ N) :
    Within S.I (a + BitVec.ofNat 64 o, n) := fun x hit =>
  h.own _ (.tail _ (.tail _ mem)) x (RV64.Chain.part_slice fit x hit)

/-- An output of the transaction. -/
theorem Behind.output (h : Behind G S r A P B O Z T D ins wits outs W M heap)
    (read : TxRead G r A P B O ins wits outs ps qs D Q M t) (lt : j < outs.length) :
    OutputAt G S (B + BitVec.ofNat 64 (32 * j)) outs[j] := by
  have few := read.outputs.few
  have row := elem_owned (size := 4) read.outputs.rows lt
  have value := h.keep (part_inside mem_outputRows (o := 32 * j) (n := 8) (by omega))
    (h.apart.output_part read.count lt (by omega))
  refine ⟨row.toShown, h.within mem_outputRows (by omega), ?_,
    h.item ((mem_txCells read.count).mpr (.inr (.inr ⟨j, lt, rfl⟩)))⟩
  rw [h.start]
  exact (value.read (by region)).trans (read.outputs.read.items j lt).value

/-- An input of the transaction with its witness. -/
theorem Behind.input (h : Behind G S r A P B O Z T D ins wits outs W M heap)
    (read : TxRead G r A P B O ins wits outs ps qs D Q M t) (lt : j < ins.length)
    (lt' : j < wits.length) (few' : wits[j].val.length < 2 ^ 32) :
    InputAt G S (A + BitVec.ofNat 64 (96 * j)) ⟨ins[j], wits[j]⟩ := by
  have few := read.inputs.few
  have row := elem_owned (size := 12) read.inputs.rows lt
  have item := read.inputs.read.items j lt
  have first := h.keep (part_inside mem_inputRows (o := 96 * j + 0) (n := 40) (by omega))
    (h.apart.input_part read.count lt (by omega) (by omega) (by omega))
  have last := h.keep (part_inside mem_inputRows (o := 96 * j + 64) (n := 32) (by omega))
    (h.apart.input_part read.count lt (by omega) (by omega) (by omega))
  rw [Nat.add_zero] at first
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at last
  have size : (ins[j].prevout.txid.bytes).length = 32 := by
    rw [Hash256.bytes, ins[j].prevout.txid.length_val]
  have ptr := (last.read (by region)).trans (read.witnesses.ptr j lt')
  have len := (last.read (by region)).trans (read.witnesses.len j lt')
  have cap := (last.read (by region)).trans (read.witnesses.cap j lt')
  have seq := (last.read (by region)).trans item.sequence
  have hash : Text G S (A + BitVec.ofNat 64 (96 * j)) ins[j].prevout.txid.bytes := by
    refine ⟨⟨Nat.mod_one _, ?_⟩, ?_, fun i lt => ?_⟩
    · rw [size]
      have wide := row.read
      simp only [Nat.reduceMul] at wide
      exact ⟨by have := wide.1; dsimp only at this ⊢; omega,
        fun i lt => wide.2 i (Nat.lt_of_lt_of_le lt (show 32 ≤ 96 by decide))⟩
    · rw [size]
      exact h.within mem_inputRows (by omega)
    · rw [h.start, first.byte (by omega)]
      exact item.hash i lt
  refine ⟨row.toShown, h.within mem_inputRows (by omega), hash, ?_,
    h.item ((mem_txCells read.count).mpr (.inl ⟨j, lt, rfl⟩)), ⟨?_, by dsimp only; omega, _, ?_,
      le_rfl, by dsimp only; omega⟩, ?_, ?_⟩
  all_goals dsimp only
  · rw [h.start]
    exact (first.read (by region)).trans item.index
  · rw [h.start, BitVec.add_assoc]
    exact len
  · rw [h.start, BitVec.add_assoc]
    exact cap
  · unfold Given.data
    rw [h.start, ptr]
    refine rows_all fun u less => ⟨?_, h.within (mem_itemRows lt') (by omega),
      h.item ((mem_txCells read.count).mpr (.inr (.inl ⟨j, lt', u, less, rfl⟩)))⟩
    exact (elem_owned (size := 3) (read.witnesses.rows j lt') less).toShown
  · rw [h.start]
    exact seq

/-- The structure in memory is the transaction. -/
theorem TxRead.made (read : TxRead G r A P B O ins wits outs ps qs D Q M t)
    (h : Behind G S r A P B O Z T D ins wits outs W M heap)
    (few : ∀ w ∈ wits, w.val.length < 2 ^ 32)
    (msg : Shown G.p.readable 8 (r 10, 64)) (inputs : (slots tx).map (·.input) = ins)
    (items : (slots tx).map (·.witness) = wits) (outputs : tx.body.outputs.val = outs)
    (version : readLE M (r 10) 4 = BitVec.ofNat 64 tx.body.version.toNat)
    (lock : readLE M (r 10 + 56#64) 4 = BitVec.ofNat 64 tx.body.lockTime.toNat) :
    TxAt G S (r 10) tx := by
  have few₁ := read.inputs.few
  have few₂ := read.outputs.few
  have same := h.msg
  have count : (slots tx).length = ins.length := by rw [← inputs, List.length_map]
  subst outputs
  refine ⟨msg, h.own _ (.head _), ?_, ⟨?_, by omega, _, ?_, le_rfl, by omega⟩, ?_,
    ⟨?_, by omega, _, ?_, le_rfl, by omega⟩, ?_, ?_⟩
  · rw [h.start]
    exact (same.read (by region)).trans version
  · rw [h.start, count, BitVec.add_assoc]
    exact (same.read (by region)).trans read.inputs.len
  · rw [h.start, count, BitVec.add_assoc]
    exact (same.read (by region)).trans read.inputs.cap
  · unfold Given.data
    rw [h.start, (same.read (by region)).trans read.inputs.ptr]
    refine rows_all fun u less => ?_
    have less' : u < ins.length := by omega
    have less₂ : u < wits.length := by have := read.count; omega
    refine ⟨(elem_owned (size := 1) read.inputs.cells less').toShown,
      h.within mem_inputPtrs (by omega), ?_⟩
    have keep := h.keep (part_inside mem_inputPtrs (o := 8 * u) (n := 8) (by omega))
      (h.apart.input_ptr read.count less')
    rw [Given.data, h.start, (keep.read (by region)).trans (read.inputs.read.ptrs u less')]
    have one := h.input read less' less₂ (few _ (List.getElem_mem less₂))
    have pair : (slots tx)[u] = ⟨ins[u], wits[u]⟩ := by
      simp only [← inputs, ← items, List.getElem_map]
    rwa [pair]
  · rw [h.start, BitVec.add_assoc]
    exact (same.read (by region)).trans read.outputs.len
  · rw [h.start, BitVec.add_assoc]
    exact (same.read (by region)).trans read.outputs.cap
  · unfold Given.data
    rw [h.start, (same.read (by region)).trans read.outputs.ptr]
    refine rows_all fun u less => ⟨(elem_owned (size := 1) read.outputs.cells less).toShown,
      h.within mem_outputPtrs (by omega), ?_⟩
    have keep := h.keep (part_inside mem_outputPtrs (o := 8 * u) (n := 8) (by omega))
      (h.apart.output_ptr read.count less)
    rw [Given.data, h.start, (keep.read (by region)).trans (read.outputs.read.ptrs u less)]
    exact h.output read less
  · rw [h.start]
    exact (same.read (by region)).trans lock

end BtcLean.Impl.ISA.RV64.Decode
