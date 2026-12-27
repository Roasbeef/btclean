import BtcLean.Impl.ISA.RV64.Decode.InputLink
import BtcLean.Impl.ISA.RV64.Decode.OutputLink
import BtcLean.Impl.ISA.RV64.Decode.ScriptPlan

/-!
  # The way to the scripts of a transaction

  Checked claims:

  * `TxRead.ptr_far`, `TxRead.input_far`, `TxRead.output_far`: the slices of the scripts are not
    at the other parts of the transaction.
  * `TxRead.input_link`, `TxRead.output_link`: the copy loops find each input and output.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Go

variable {G : Program} {r : Nat → Word} {A P B O : Word} {ins : List TxIn}
  {wits : List WitnessStack} {outs : List TxOut} {ps qs D : Nat → Word} {Q : Nat → Nat → Word}
  {M : Memory} {t : Arena} {W : List (Word × Nat)} {j : Nat}

/-- A part of a range of the transaction. -/
theorem part_inside {a : Word} {N o n : Nat} (mem : (a, N) ∈ W) (fit : o + n ≤ N) :
    Inside [(a + BitVec.ofNat 64 o, n)] W := fun q one x hit => by
  obtain rfl := List.mem_singleton.mp one
  exact ⟨_, mem, RV64.Chain.part_slice fit x hit⟩

/-- The address of an input is not in a slice. -/
theorem ArraysApart.input_ptr (h : ArraysApart A P B O D wits ins.length outs.length)
    (same : wits.length = ins.length) (lt : j < ins.length) :
    ∀ c ∈ txCells A B D ins wits outs, Apart (P + BitVec.ofNat 64 (8 * j), 8) (c.1, 24) :=
  txCells_far same (fun t lt' => (apart_parts h.ap (by omega) (by omega)).symm)
    (fun t lt' => (apart_part (h.items t lt' (P, 8 * ins.length) (by simp [arrayRanges]))
      (by omega)).symm)
    fun t lt' => (apart_parts h.bp (by omega) (by omega)).symm

/-- The address of an output is not in a slice. -/
theorem ArraysApart.output_ptr (h : ArraysApart A P B O D wits ins.length outs.length)
    (same : wits.length = ins.length) (lt : j < outs.length) :
    ∀ c ∈ txCells A B D ins wits outs, Apart (O + BitVec.ofNat 64 (8 * j), 8) (c.1, 24) :=
  txCells_far same (fun t lt' => apart_parts h.oa (by omega) (by omega))
    (fun t lt' => (apart_part (h.items t lt' (O, 8 * outs.length) (by simp [arrayRanges]))
      (by omega)).symm)
    fun t lt' => (apart_parts h.bo (by omega) (by omega)).symm

/-- The parts of an input without its script are not in a slice. -/
theorem ArraysApart.input_part (h : ArraysApart A P B O D wits ins.length outs.length)
    (same : wits.length = ins.length) (lt : j < ins.length) (few : ins.length < 2 ^ 32)
    {o n : Nat} (fit : o + n ≤ 96) (off : o + n ≤ 40 ∨ 64 ≤ o) :
    ∀ c ∈ txCells A B D ins wits outs, Apart (A + BitVec.ofNat 64 (96 * j + o), n) (c.1, 24) :=
  txCells_far same (fun t lt' => parts_apart (n := 96 * ins.length) (by omega) (by omega)
      (by omega) (by omega))
    (fun t lt' => (apart_part (h.items t lt' (A, 96 * ins.length) (by simp [arrayRanges]))
      (by omega)).symm)
    fun t lt' => (apart_parts h.ba (by omega) (by omega)).symm

/-- The value of an output is not in a slice. -/
theorem ArraysApart.output_part (h : ArraysApart A P B O D wits ins.length outs.length)
    (same : wits.length = ins.length) (lt : j < outs.length) (few : outs.length < 2 ^ 32) :
    ∀ c ∈ txCells A B D ins wits outs, Apart (B + BitVec.ofNat 64 (32 * j), 8) (c.1, 24) :=
  txCells_far same (fun t lt' => apart_parts h.ba (by omega) (by omega))
    (fun t lt' => (apart_part (h.items t lt' (B, 32 * outs.length) (by simp [arrayRanges]))
      (by omega)).symm)
    fun t lt' => parts_apart (n := 32 * outs.length) (by omega) (by omega) (by omega) (by omega)

/-- The copy loops find each input. -/
theorem TxRead.input_link (h : TxRead G r A P B O ins wits outs ps qs D Q M t)
    (apart : ArraysApart A P B O D wits ins.length outs.length)
    (few : ∀ w ∈ wits, w.val.length < 2 ^ 32) (lt : j < ins.length) :
    InputLink G (txRows A P B O D ins wits outs W) M (txCells A B D ins wits outs) P
      (A + BitVec.ofNat 64 (96 * j)) (D j) j
      ((wits.map fun w => w.val.length).getD j 0) := by
  have size := h.inputs.few
  have lt' : j < wits.length := by have := h.count; omega
  have count : (wits.map fun w => w.val.length).getD j 0 = wits[j].val.length := by simp [lt']
  have row := elem_owned (size := 12) h.inputs.rows lt
  have cell := elem_owned (size := 1) h.inputs.cells lt
  have shift : A + BitVec.ofNat 64 (96 * j) + 64#64 = A + BitVec.ofNat 64 (96 * j + 64) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [count]
  refine ⟨h.inputs.read.ptrs j lt, h.witnesses.len j lt', h.witnesses.ptr j lt',
    few _ (List.getElem_mem lt'), cell.toShown, row.toShown,
    part_inside mem_inputPtrs (by omega), ?_, apart.input_ptr h.count lt, ?_⟩
  · rw [shift]
    exact part_inside mem_inputRows (by omega)
  · rw [shift]
    exact apart.input_part h.count lt (by omega) (by omega) (by omega)

/-- The copy loops find each output. -/
theorem TxRead.output_link (h : TxRead G r A P B O ins wits outs ps qs D Q M t)
    (apart : ArraysApart A P B O D wits ins.length outs.length) (lt : j < outs.length) :
    OutputLink G (txRows A P B O D ins wits outs W) M (txCells A B D ins wits outs) O
      (B + BitVec.ofNat 64 (32 * j)) j := by
  have row := elem_owned (size := 4) h.outputs.rows lt
  have cell := elem_owned (size := 1) h.outputs.cells lt
  exact ⟨h.outputs.read.ptrs j lt, cell.toShown, row.toShown,
    part_inside mem_outputPtrs (by omega), apart.output_ptr h.count lt⟩

end BtcLean.Impl.ISA.RV64.Decode
