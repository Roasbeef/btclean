import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Script.Interpreter.SigVersion

/-!
  # The operands of one call of btcd's opcodeCheckMultiSig

  From the top of the stack the opcode finds the number of keys, the keys, the
  number of signatures, the signatures and one extra item. The script is a
  legacy script or the script of a version-zero witness program.

  Checked claims:
  * The position of each operand on the stack.
  * The loops take the keys and the signatures from the last to the first.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script (SigVersion)

/-- The addresses and the operands of one call. -/
structure Call where
  /-- The current goroutine. -/
  thread : Word
  /-- The return link of the opcode. -/
  back : Word
  /-- The return link that the caller has saved in its own frame. -/
  outer : Word
  /-- The script engine. -/
  vm : Word
  /-- The array of the main stack. -/
  main : Word
  /-- The number of items below the operands. -/
  below : Nat
  /-- The number of operations that the script has counted so far. -/
  ops : Nat
  /-- The script belongs to a version-zero witness program. -/
  witness : Bool
  /-- The extra item. -/
  dummy : Item
  /-- The signatures. The last one is nearest to the top. -/
  sigs : List Item
  /-- The number of signatures. -/
  need : Item
  /-- The keys. The last one is nearest to the top. -/
  keys : List Item
  /-- The number of keys. -/
  total : Item
  /-- The rows of the main stack. -/
  rows : Nat := 1003

/-- The rules for the signature hash. -/
def Call.version (c : Call) : SigVersion := if c.witness then .witnessV0 else .base

/-- The rules allow ECDSA signatures. -/
theorem Call.ecdsa (c : Call) : c.version ≠ .tapscript := by
  unfold version
  split <;> decide

/-- The operands from the bottom to the top. -/
def Call.items (c : Call) : List Item :=
  c.dummy :: (c.sigs ++ c.need :: (c.keys ++ [c.total]))

variable {c : Call} {i : Nat}

/-- The number of operands. -/
theorem Call.items_length : c.items.length = c.sigs.length + c.keys.length + 3 := by
  simp only [items, List.length_cons, List.length_append, List.length_nil]
  omega

/-- The number of keys is on top. -/
theorem Call.item_total : c.items[c.sigs.length + c.keys.length + 2]? = some c.total := by
  rw [items, show c.sigs.length + c.keys.length + 2 =
    (c.sigs.length + (c.keys.length + 1)) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega)]
  simp

/-- The keys follow from the last to the first. -/
theorem Call.item_key (lt : i < c.keys.length) :
    c.items[c.sigs.length + 2 + i]? = some c.keys[i] := by
  rw [items, show c.sigs.length + 2 + i = (c.sigs.length + (i + 1)) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
  simp [List.getElem?_append_left lt, lt]

/-- The number of signatures lies below the keys. -/
theorem Call.item_need : c.items[c.sigs.length + 1]? = some c.need := by
  rw [items, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
  simp

/-- The signatures follow from the last to the first. -/
theorem Call.item_sig (lt : i < c.sigs.length) : c.items[1 + i]? = some c.sigs[i] := by
  rw [items, Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left lt]
  simp [lt]

/-- The extra item is the lowest operand. -/
theorem Call.item_dummy : c.items[0]? = some c.dummy := rfl

/-- The key that the pass `i` takes. -/
theorem key_item (lt : i < c.keys.length) :
    ∃ x, c.keys.reverse[i]? = some x ∧
      c.items[c.sigs.length + 2 + (c.keys.length - (i + 1))]? = some x := by
  refine ⟨c.keys[c.keys.length - (i + 1)], ?_, Call.item_key (by omega)⟩
  rw [List.getElem?_reverse (by omega), show c.keys.length - 1 - i = c.keys.length - (i + 1) by
    omega, List.getElem?_eq_getElem (by omega)]

/-- The signature that the pass `i` takes. -/
theorem sig_item (lt : i < c.sigs.length) :
    ∃ x, c.sigs.reverse[i]? = some x ∧ c.items[1 + (c.sigs.length - (i + 1))]? = some x := by
  refine ⟨c.sigs[c.sigs.length - (i + 1)], ?_, Call.item_sig (by omega)⟩
  rw [List.getElem?_reverse (by omega), show c.sigs.length - 1 - i = c.sigs.length - (i + 1) by
    omega, List.getElem?_eq_getElem (by omega)]

end BtcLean.Impl.ISA.Multisig
