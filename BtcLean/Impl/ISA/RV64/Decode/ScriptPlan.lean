import BtcLean.Impl.ISA.RV64.Decode.CopyPlan
import BtcLean.Impl.ISA.RV64.Decode.TxCells

/-!
  # The scripts of a transaction before they are copied

  Checked claims:

  * `TxRead.plan`: the scripts of the transaction are a plan for the copy loops.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Go

variable {G : Program} {r : Nat → Word} {A P B O Z : Word} {ins : List TxIn}
  {wits : List WitnessStack} {outs : List TxOut} {ps qs D : Nat → Word} {Q : Nat → Nat → Word}
  {M : Memory} {t : Arena} {W : List (Word × Nat)}

/-- The ranges of the transaction and the ranges of the caller. -/
abbrev txRows (A P B O : Word) (D : Nat → Word) (ins : List TxIn) (wits : List WitnessStack)
    (outs : List TxOut) (W : List (Word × Nat)) : List (Word × Nat) :=
  stackRanges D wits ++ (arrayRanges A P B O ins.length outs.length ++ W)

/-- The array of the inputs is a range of the transaction. -/
theorem mem_inputRows : (A, 96 * ins.length) ∈ txRows A P B O D ins wits outs W := by
  simp [txRows, arrayRanges]

/-- The array of the addresses of the inputs is a range of the transaction. -/
theorem mem_inputPtrs : (P, 8 * ins.length) ∈ txRows A P B O D ins wits outs W := by
  simp [txRows, arrayRanges]

/-- The array of the outputs is a range of the transaction. -/
theorem mem_outputRows : (B, 32 * outs.length) ∈ txRows A P B O D ins wits outs W := by
  simp [txRows, arrayRanges]

/-- The array of the addresses of the outputs is a range of the transaction. -/
theorem mem_outputPtrs : (O, 8 * outs.length) ∈ txRows A P B O D ins wits outs W := by
  simp [txRows, arrayRanges]

/-- The array of the items of a witness is a range of the transaction. -/
theorem mem_itemRows {j : Nat} (lt : j < wits.length) :
    (D j, 24 * wits[j].val.length) ∈ txRows A P B O D ins wits outs W :=
  List.mem_append_left _ (List.mem_mapIdx.mpr ⟨j, lt, rfl⟩)

/-- An aligned part of an aligned range. -/
theorem owned_part {read write : Word → Prop} {a : Word} {n o k : Nat}
    (h : Owned read write 8 (a, n)) (fit : 8 * o + k ≤ n) :
    Owned read write 8 (a + BitVec.ofNat 64 (8 * o), k) := by
  refine ⟨⟨?_, h.read.field _ _ fit⟩, h.write.field _ _ fit⟩
  have low := h.aligned
  dsimp only at low ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- An input script is staged. -/
theorem TxRead.input_staged (h : TxRead G r A P B O ins wits outs ps qs D Q M t) {j : Nat}
    (lt : j < ins.length) : Staged G (txRows A P B O D ins wits outs W) t.kept M
      (A + BitVec.ofNat 64 (96 * j) + 40#64, ins[j].scriptSig.code.val) (ps j) := by
  have few := h.inputs.few
  have row := elem_owned (size := 12) h.inputs.rows lt
  have item := h.inputs.read.items j lt
  refine ⟨⟨_, _, 96 * j + 40, mem_inputRows, by omega, by omega, ?_⟩, ?_, item.ptr, ?_,
    item.script, h.inputs.read.inside j lt, h.inputs.shown j lt⟩
  · dsimp only
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · exact owned_part (o := 5) row (by omega)
  · dsimp only
    rw [BitVec.add_assoc]
    exact item.len

/-- An output script is staged. -/
theorem TxRead.output_staged (h : TxRead G r A P B O ins wits outs ps qs D Q M t) {j : Nat}
    (lt : j < outs.length) : Staged G (txRows A P B O D ins wits outs W) t.kept M
      (B + BitVec.ofNat 64 (32 * j) + 8#64, outs[j].scriptPubKey.code.val) (qs j) := by
  have few := h.outputs.few
  have row := elem_owned (size := 4) h.outputs.rows lt
  have item := h.outputs.read.items j lt
  refine ⟨⟨_, _, 32 * j + 8, mem_outputRows, by omega, by omega, ?_⟩, ?_, item.ptr, ?_,
    item.script, h.outputs.read.inside j lt, h.outputs.shown j lt⟩
  · dsimp only
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · exact owned_part (o := 1) row (by omega)
  · dsimp only
    rw [BitVec.add_assoc]
    exact item.len

/-- A witness item is staged. -/
theorem TxRead.item_staged (h : TxRead G r A P B O ins wits outs ps qs D Q M t) {j u : Nat}
    (lt : j < wits.length) (lt' : u < wits[j].val.length) (small : wits[j].val.length < 2 ^ 32) :
    Staged G (txRows A P B O D ins wits outs W) t.kept M
      (D j + BitVec.ofNat 64 (24 * u), wits[j].val[u].val) (Q j u) := by
  have row := elem_owned (size := 3) (h.witnesses.rows j lt) lt'
  have read := h.witnesses.items j lt
  have item := read.items u lt'
  exact ⟨⟨_, _, 24 * u, mem_itemRows lt, by omega, by omega, rfl⟩, row, item.ptr, item.len,
    item.bytes, read.inside u lt', read.shown u lt'⟩

/-- The scripts of the transaction are a plan for the copy loops. -/
theorem TxRead.plan (h : TxRead G r A P B O ins wits outs ps qs D Q M t)
    (pairs : (txRows A P B O D ins wits outs W).Pairwise Apart)
    (few : ∀ w ∈ wits, w.val.length < 2 ^ 32)
    (total : cellBytes (txCells A B D ins wits outs) = t.used) (small : t.used < 2 ^ 32)
    (array : Owned G.p.readable G.p.writable 1 (Z, t.used)) :
    CopyPlan G (txRows A P B O D ins wits outs W) t.kept M Z t.used
      (txCells A B D ins wits outs) where
  apart := txCells_apart (.of pairs) h.count (by have := h.inputs.few; omega)
    (by have := h.outputs.few; omega) few
  staged c mem := by
    rcases (mem_txCells h.count).mp mem with ⟨j, lt, rfl⟩ | ⟨j, lt, u, lt', rfl⟩ | ⟨j, lt, rfl⟩
    · exact ⟨_, h.input_staged lt⟩
    · exact ⟨_, h.item_staged lt lt' (few _ (List.getElem_mem lt))⟩
    · exact ⟨_, h.output_staged lt⟩
  total := total
  small := small
  array := array

end BtcLean.Impl.ISA.RV64.Decode
