import BtcLean.Impl.ISA.MultisigFilled

/-!
  # The call of btcd's opcodeCheckMultiSig on a stack with all operands

  The main stack lists its top item first, but a call lists the keys and the
  signatures from the bottom to the top. This module takes the operands of a
  call from the stack.

  Checked claims:
  * Every item of the call is an operand on the stack.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {c : Call}
  {start : Memory} {total need dummy x : Item} {ks sg rest : List Item} {i : Nat}

/-- The same call with these operands. The lists have the top item first. -/
abbrev Call.full (c : Call) (total need dummy : Item) (ks sg rest : List Item) : Call :=
  { c with
    below := rest.length, dummy := dummy, sigs := sg.reverse, need := need, keys := ks.reverse,
    total := total }

/-- The operands are the first items of the stack. -/
theorem Call.full_items : (c.full total need dummy ks sg rest).items.reverse ++ rest =
    total :: (ks ++ need :: (sg ++ dummy :: rest)) := by
  simp [Call.items]

/-- The operands do not change the script version. -/
theorem Call.full_version : (c.full total need dummy ks sg rest).version = c.version := rfl

/-- The size of the stack. -/
theorem Call.full_length : (c.full total need dummy ks sg rest).below +
    (c.full total need dummy ks sg rest).items.length =
      (total :: (ks ++ need :: (sg ++ dummy :: rest))).length := by
  rw [← Call.full_items (c := c), List.length_append, List.length_reverse, Nat.add_comm]

/-- The stack holds the items of the call. -/
theorem Stock.full
    (h : Stock p H a I J c start (total :: (ks ++ need :: (sg ++ dummy :: rest))))
    (at_ : (c.full total need dummy ks sg rest).items[i]? = some x) :
    Operand p J c.main start (rest.length + i) x := by
  rw [← Call.full_items (c := c)] at h
  generalize (c.full total need dummy ks sg rest).items = l at at_ h
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  have lt1 : l.length - 1 - i < l.reverse.length := by rw [List.length_reverse]; omega
  have same : l.reverse[l.length - 1 - i] = x := by
    rw [List.getElem_reverse, ← eq]
    congr 1
    omega
  have := h.nth (front := []) lt1
  rwa [same, show l.reverse.length - (l.length - 1 - i + 1) = i by
    rw [List.length_reverse]; omega] at this

end BtcLean.Impl.ISA.Multisig
