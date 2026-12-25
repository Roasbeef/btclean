import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.Spend.MultisigStep

/-!
  # The operands of CHECKMULTISIG on the machine stack

  The machine code counts the elements of the stack from the top. The
  reference splits a list. These are the same operands.

  Checked claims:
  * `signatures_get` and `pubkeys_get`: the position of every signature and
    of every key.
  * `signedCode_rule`: the removal of the signatures from the script code is
    the one of the reference.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Core
open BtcLean.Script (Context SigVersion findAndDelete pushEncoding)
open BtcLean.Script.Interpreter (matchSignatures)

variable {rows : List StackRow} {i keys sigs : Nat} {version : SigVersion} {code sig : List UInt8}

/-- The elements are counted from the top. -/
theorem stackItems_get (lt : i < (stackItems rows).length) :
    (stackItems rows)[i] =
      (rows[rows.length - (i + 1)]'(by rw [stackItems_length] at lt; omega)).bytes := by
  simp only [stackItems, List.getElem_reverse, List.getElem_map, List.length_map]
  congr 2
  omega

/-- The signatures of the reference, from the top. -/
def signatures (rows : List StackRow) (keys sigs : Nat) : List (List UInt8) :=
  ((stackItems rows).drop (keys + 2)).take sigs

/-- The keys of the reference, from the top. -/
def pubkeys (rows : List StackRow) (keys : Nat) : List (List UInt8) :=
  ((stackItems rows).drop 1).take keys

theorem signatures_length (enough : keys + 2 + sigs ≤ rows.length) :
    (signatures rows keys sigs).length = sigs := by
  simp [signatures, stackItems_length]
  omega

theorem pubkeys_length (enough : keys + 1 ≤ rows.length) : (pubkeys rows keys).length = keys := by
  simp [pubkeys, stackItems_length]
  omega

/-- The signatures start below the keys and both counts. -/
theorem signatures_get (enough : keys + 2 + sigs ≤ rows.length)
    (lt : i < (signatures rows keys sigs).length) : (signatures rows keys sigs)[i] =
      (rows[rows.length - (keys + 3 + i)]'(by omega)).bytes := by
  simp only [signatures, List.getElem_take, List.getElem_drop, stackItems_get]
  congr 2
  omega

/-- The keys start below their count. -/
theorem pubkeys_get (enough : keys + 1 ≤ rows.length) (lt : i < (pubkeys rows keys).length) :
    (pubkeys rows keys)[i] = (rows[rows.length - (2 + i)]'(by omega)).bytes := by
  simp only [pubkeys, List.getElem_take, List.getElem_drop, stackItems_get]
  congr 2
  omega

/-- The script code after the removal of one signature. -/
def stripped (version : SigVersion) (code sig : List UInt8) : List UInt8 :=
  if version = .base then findAndDelete code (pushEncoding sig) else code

/-- The removal makes no code longer. -/
theorem stripped_length : (stripped version code sig).length ≤ code.length := by
  unfold stripped
  split
  · exact Script.findAndDelete_length_le ..
  · exact le_rfl

/-- The script code that the signatures sign. -/
def signedCode (code : List UInt8) (version : SigVersion) (rows : List StackRow)
    (keys sigs : Nat) : List UInt8 :=
  (signatures rows keys sigs).foldl (stripped version) code

/-- It is not longer than the whole script code. -/
theorem signedCode_length : (signedCode code version rows keys sigs).length ≤ code.length := by
  unfold signedCode
  generalize signatures rows keys sigs = left
  induction left generalizing code with
  | nil => exact le_rfl
  | cons sig left ih => exact ih.trans stripped_length

/-- This is the rule of the reference. -/
theorem signedCode_rule : signedCode code version rows keys sigs =
    if version = .base then (((stackItems rows).drop (keys + 2)).take sigs).foldl
      (fun code sig => findAndDelete code (pushEncoding sig)) code
    else code := by
  unfold signedCode signatures
  by_cases eq : version = .base
  · rw [ite_eq_left eq]
    congr 1
    funext code sig
    exact ite_eq_left eq
  · rw [ite_eq_right eq]
    generalize ((stackItems rows).drop (keys + 2)).take sigs = left
    induction left with
    | nil => rfl
    | cons sig left ih => rw [List.foldl_cons, stripped, ite_eq_right eq, ih]

/-- The answer of the matching loop. -/
def matched (code : List UInt8) (c : Context) (rows : List StackRow) (keys sigs : Nat) :
    Except Script.ScriptError Bool :=
  matchSignatures c (signedCode code c.sigVersion rows keys sigs) (signatures rows keys sigs)
    (pubkeys rows keys)

end BtcLean.Impl.ISA.Spend
