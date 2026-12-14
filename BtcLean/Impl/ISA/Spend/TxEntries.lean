import BtcLean.Impl.ISA.Spend.TxSelected
import BtcLean.Impl.ISA.Spend.TxView

/-!
  # Reading every input and output of the stripped transaction

  The two nested tables point at distinct arrays. Scripts occupy two
  contiguous pools, except that the selected input uses its original
  caller location. No script in the other records needs to tokenize.

  Checked claims:
  * An arbitrary input index recovers its own record and script.
  * An arbitrary output index recovers its own record and script.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace Loader

variable {m : Memory} {body : TxBody} {i : Nat} {input : TxIn}
  {sig pk : List UInt8} {tail : List Segment}
  (l : Loader m body i input sig pk tail)

include l

/-- Every input slot, including the selected one, reaches the original record and
the exact bytes of its unlocking script. -/
theorem inputAt (j : Nat) (hj : j < body.inputs.val.length) :
    readLE m (0x1000000 + word (8 * j)) 8 = inputPtr i j ∧
    TxRecord.InputAt m (inputPtr i j) (inputScript body i j) body.inputs.val[j] ∧
    ∀ k (hk : k < body.inputs.val[j].scriptSig.code.val.length),
      m (inputScript body i j + word k) = body.inputs.val[j].scriptSig.code.val[k].toBitVec := by
  refine ⟨l.slot j hj, ?_⟩
  by_cases eq : i = j
  · subst j
    have which := (List.getElem?_eq_some_iff.mp l.selected).choose_spec
    simpa only [inputPtr, inputScript, which, ite_true] using l.selectedData
  · constructor
    · rw [inputPtr, ite_eq_right eq]
      exact TxRecord.inputsAt (l.later (Segment.listed (i := 8) rfl) (of_decide_eq_true rfl)) j hj
    · intro k hk
      rw [inputScript, ite_eq_right eq]
      let xs := body.inputs.val.map (fun x => x.scriptSig.code.val)
      have fit : j < xs.length := by simpa only [xs, List.length_map] using hj
      have byte := poolAt (base := 0x3000000) (xs := xs)
        (l.later (Segment.listed (i := 10) rfl) (of_decide_eq_true rfl)) j fit k
        (by simpa only [xs, List.getElem_map] using hk)
      simpa only [xs, List.getElem_map] using byte

/-- Every output slot reaches the corresponding amount, script header and script bytes. -/
theorem outputAt (j : Nat) (hj : j < body.outputs.val.length) :
    readLE m (0x2000000 + word (8 * j)) 8 = outputPtr j ∧
    TxRecord.OutputAt m (outputPtr j) (outputScript body j) body.outputs.val[j] ∧
    ∀ k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
      m (outputScript body j + word k) = body.outputs.val[j].scriptPubKey.code.val[k].toBitVec := by
  refine ⟨slotAt j hj (fun k hk _ => ?_), ?_, ?_⟩
  · exact l.later (Segment.listed (i := 7) rfl) (of_decide_eq_true rfl) k hk
  · exact TxRecord.outputsAt (l.later (Segment.listed (i := 9) rfl) (of_decide_eq_true rfl)) j hj
  · intro k hk
    let xs := body.outputs.val.map (fun x => x.scriptPubKey.code.val)
    have fit : j < xs.length := by simpa only [xs, List.length_map] using hj
    have byte := poolAt (base := 0x3200000) (xs := xs)
      (l.later (Segment.listed (i := 11) rfl) (of_decide_eq_true rfl)) j fit k
      (by simpa only [xs, List.getElem_map] using hk)
    simpa only [outputScript, xs, List.getElem_map] using byte

end Loader

end BtcLean.Impl.ISA.Spend.TxFixture
