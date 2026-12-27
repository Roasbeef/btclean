import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # A transaction without the script of its signed input

  The example memories of btcd hold a script of at most 10,000 bytes for the signed input. For a
  longer script, a memory first holds the transaction with an empty script there. Then the long
  script goes to a place of its own.

  Checked claims:
  * The transaction without the script has the same number of inputs, and it is not larger.
  * Each input script of a transaction in a block has at most one MiB.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Serialize

variable {body : TxBody} {i : Nat} {input : TxIn}

/-- The input with an empty script. -/
def mute (input : TxIn) : TxIn := { input with scriptSig := ⟨⟨[], by decide⟩⟩ }

/-- The transaction with an empty script in the signed input. -/
def muted (body : TxBody) (i : Nat) (input : TxIn) : TxBody :=
  { body with inputs := ⟨body.inputs.val.set i (mute input), by
      rw [List.length_set]
      exact body.inputs.property⟩ }

/-- Without the script, the transaction still has the same number of inputs. -/
theorem muted_inputs : (muted body i input).inputs.val.length = body.inputs.val.length :=
  List.length_set

private theorem sum_set {xs : List TxIn} {y : TxIn} (zero : y.scriptSig.code.val.length = 0) :
    ((xs.set i y).map fun one => one.scriptSig.code.val.length).sum ≤
      (xs.map fun one => one.scriptSig.code.val.length).sum := by
  induction xs generalizing i with
  | nil => exact le_rfl
  | cons z zs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      have := @ih i
      omega

/-- The transaction without the script has the same bounds. -/
theorem TxLimits.muted (h : TxLimits body) : TxLimits (muted body i input) :=
  ⟨muted_inputs.trans_le h.inputs, h.outputs, (sum_set rfl).trans h.unlocking, h.locking⟩

/-- The signed input is still there, with an empty script. -/
theorem muted_selected (selected : body.inputs.val[i]? = some input) :
    (Spend.muted body i input).inputs.val[i]? = some (mute input) :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).choose

/-- An input script is a part of the transaction. -/
theorem TxLimits.script (h : TxLimits body) (selected : body.inputs.val[i]? = some input) :
    input.scriptSig.code.val.length ≤ 2 ^ 20 :=
  (List.le_sum_of_mem (List.mem_map.mpr ⟨input, List.mem_of_getElem? selected, rfl⟩)).trans
    h.unlocking

end BtcLean.Impl.ISA.Spend
