import BtcLean.Impl.ISA.RV64.Chain.TransactionSize
import BtcLean.Impl.ISA.RV64.Parse.TxPlan

/-!
  # The parts of a transaction as Core stores them

  Core stores one vector of inputs with their witness stacks and one vector of
  outputs for each form of a transaction.

  Checked claims:
  * `fits_legacy`, `fits_empty`, `fits_segwit`: the parts of the three forms.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Serialize
open Chain

/-- A transaction has these parts. -/
structure TxFits (tx : Tx) (ver : UInt32) (xs : List SegwitInput) (ys : List TxOut)
    (time : UInt32) : Prop where
  /-- The version. -/
  version : tx.body.version = ver
  /-- The inputs. -/
  inputs : tx.body.inputs.val = xs.map SegwitInput.input
  /-- The outputs. -/
  outputs : tx.body.outputs.val = ys
  /-- The lock time. -/
  lockTime : tx.body.lockTime = time
  /-- The witness stacks. -/
  witness : witnessStacks tx = xs.map fun x => x.witness.val.map Subtype.val
  /-- The form tells if there is witness data. -/
  form : tx.isSegWit = true ↔ ∃ x ∈ xs, x.witness.NonEmpty

variable {ver time : UInt32} {ins : CountedList TxIn} {outs : CountedList TxOut}
  {wits : List WitnessStack}

/-- An input without witness data. -/
def bare (x : TxIn) : SegwitInput := ⟨x, ⟨[], by simp⟩⟩

/-- A legacy transaction. -/
theorem fits_legacy (some : ins.val ≠ []) :
    TxFits (.legacy ⟨ver, ins, outs, time⟩ some) ver (ins.val.map bare) outs.val time := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩
  · rw [List.map_map]
    exact (List.map_id _).symm
  · refine List.ext_getElem (by simp [witnessStacks, Tx.body]) fun i lt _ => ?_
    simp [witnessStacks, Tx.inputWitness, bare]
  · constructor
    · intro no
      cases no
    · rintro ⟨x, mem, full⟩
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem
      exact absurd rfl full

/-- The transaction without inputs and outputs. -/
theorem fits_empty : TxFits (.empty ver time) ver [] [] time :=
  ⟨rfl, rfl, rfl, rfl, rfl, by simp [Tx.isSegWit]⟩

/-- A transaction with witness data. -/
theorem fits_segwit
    (some : ∃ x, x ∈ (zipInputs ins wits).val ∧ x.witness.NonEmpty) :
    TxFits (.segwit ver (zipInputs ins wits) outs time some) ver
        (List.zipWith SegwitInput.mk ins.val wits) outs.val time := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [witnessStacks_segwit, segwitWitnesses, List.map_map]
    rfl
  · exact ⟨fun _ => some, fun _ => rfl⟩

end BtcLean.Impl.ISA.RV64.Parse
