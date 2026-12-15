import BtcLean.Impl.ISA.Spend.KeyHashCodeBytes

/-!
  # The copied inputs in a legacy signing transaction

  The position of an input, including when two records coincide,
  decides whether it receives the measured script. Sequence changes
  and the final ANYONECANPAY projection are separate operations.

  Checked claims:
  * Replacing the scripts keeps every outpoint and sequence in order.
  * NONE and SINGLE zero only the unsigned sequences.
  * ANYONECANPAY keeps the selected modified record alone.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyInputs

open BtcLean.Script.Sighash BtcLean.Serialize

/-- The script-replacement pass keeps the selected slot's outpoint
and sequence and blanks every other unlocking script. -/
def setScripts (code : Script) (index : Nat) (inputs : CountedList TxIn) :
    CountedList TxIn :=
  ⟨inputs.val.mapIdx fun j x =>
    { x with scriptSig := if j == index then code else emptyScript },
    by rw [List.length_mapIdx]; exact inputs.property⟩

/-- The final signing record at the same position as the original input. -/
def replace (code : Script) (index : Nat) (hashType : UInt32) (j : Nat) (x : TxIn) : TxIn :=
  ⟨x.prevout, if j == index then code else emptyScript,
    if !(j == index) && (isNone hashType || isSingle hashType) then 0 else x.sequence⟩

/-- Apply the sequence update to the already replaced script vector. -/
def patched (code : Script) (index : Nat) (hashType : UInt32) (inputs : CountedList TxIn) :
    CountedList TxIn :=
  let updated := setScripts code index inputs
  ⟨updated.val.mapIdx fun j x =>
    if !(j == index) && (isNone hashType || isSingle hashType) then { x with sequence := 0 } else x,
    by rw [List.length_mapIdx]; exact updated.property⟩

/-- After the two updates, ANYONECANPAY restricts the input vector
to one slot at the original index. Other modes retain the whole vector. -/
def signing (code : Script) (index : Nat) (hashType : UInt32) (inputs : CountedList TxIn) :
    CountedList TxIn :=
  let full := patched code index hashType inputs
  if anyoneCanPay hashType then
    ⟨(full.val.drop index).take 1, (List.length_take_le _ _).trans_lt (by decide)⟩
  else full

variable {inputs : CountedList TxIn} {index j : Nat} {code : Script} {hashType : UInt32}

/-- Script replacement neither inserts nor removes any input. -/
theorem setScripts_length :
    (setScripts code index inputs).val.length = inputs.val.length := List.length_mapIdx

/-- Each script replacement operates on the record in the same slot. -/
theorem setScripts_get (hj : j < inputs.val.length) :
    (setScripts code index inputs).val[j]'(by rw [setScripts_length]; exact hj) =
      {inputs.val[j] with scriptSig := if j == index then code else emptyScript} := by
  simp only [setScripts, List.getElem_mapIdx]

/-- The sequence pass gives exactly the position-indexed updates
on the original vector, in its original order. -/
theorem patched_eq :
    (patched code index hashType inputs).val = inputs.val.mapIdx (replace code index hashType) := by
  apply List.ext_getElem
  · simp only [patched, List.length_mapIdx, setScripts_length]
  intro j _ _
  simp only [patched, setScripts, List.getElem_mapIdx, replace]
  split <;> rfl

/-- The selected slot retains its original sequence in every mode. -/
theorem selected (x : TxIn) :
    replace code index hashType index x = {x with scriptSig := code} := by
  simp [replace]

/-- ANYONECANPAY serializes exactly one modified input when the selected
index is valid, regardless of how many equal input records precede it. -/
theorem signing_single (one : anyoneCanPay hashType = true) (valid : index < inputs.val.length) :
    (signing code index hashType inputs).val = [{inputs.val[index] with scriptSig := code}] := by
  simp only [signing, one, ↓reduceIte, patched_eq, List.take_one, List.head?_drop,
    List.getElem?_mapIdx, List.getElem?_eq_getElem valid, Option.map_some, selected]
  rfl

end BtcLean.Impl.ISA.Spend.LegacyInputs
