import BtcLean.Impl.ISA.MultisigStock

/-!
  # Operands in place of the missing ones for btcd's opcodeCheckMultiSig

  The opcode may take many operands before it finds that one is missing or not
  allowed. The proofs for such a stack fill the operands that are missing with
  empty items, because the opcode never reads them. Both architectures use the
  same operands.

  Checked claims:
  * The operands that a loop takes from the stack are the first ones of the
    filled list.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {n : Nat} {c : Call}
  {start : Memory} {total need : Item} {front ks tail items : List Item}

/-- The empty item. -/
def blank : Item := ⟨0, 0, []⟩

/-- The items of a list and then empty items, up to `n` items. The last one is
nearest to the top. -/
def filled (n : Nat) (items : List Item) : List Item :=
  (items ++ List.replicate (n - items.length) blank).reverse

/-- The filled list has all operands. -/
theorem filled_length (le : items.length ≤ n) : (filled n items).length = n := by
  rw [filled, List.length_reverse, List.length_append, List.length_replicate]
  omega

/-- It starts with the items of the stack. -/
theorem filled_get {i : Nat} (lt : i < items.length) :
    (filled n items).reverse[i]? = some items[i] := by
  rw [filled, List.reverse_reverse, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]

/-- The operands that the opcode takes in a loop. -/
theorem Stock.nth {a : StackArea} (h : Stock p H a I J c start (front ++ (ks ++ tail))) {i : Nat}
    (lt : i < ks.length) :
    Operand p J c.main start (tail.length + (ks.length - (i + 1))) ks[i] := by
  have split : front ++ (ks ++ tail) =
      (front ++ ks.take i) ++ ks[i] :: (ks.drop (i + 1) ++ tail) := by
    rw [List.append_assoc, ← List.cons_append, ← List.drop_eq_getElem_cons lt,
      ← List.append_assoc (ks.take i), List.take_append_drop]
  rw [split] at h
  have := h.operand
  rwa [List.length_append, List.length_drop, Nat.add_comm] at this

/-- The same call with other operands. -/
abbrev Call.asks (c : Call) (total need : Item) (keys sigs : List Item) : Call :=
  { c with below := 0, dummy := blank, sigs := sigs, need := need, keys := keys, total := total }

/-- The stack is the same. -/
theorem Stock.asks {a : StackArea} (h : Stock p H a I J c start items) {keys sigs : List Item} :
    Stock p H a I J (c.asks total need keys sigs) start items :=
  ⟨h.stage, h.loaded, h.few, h.wide, h.rows⟩

/-- What the opcode takes from the heap before it calls the parser of a
signature, for `n` keys and `m` signatures. -/
def operandCost (H : GoHeap) (n m : Nat) : Nat :=
  H.charge (24 * n) + H.charge (8 * m) + m * H.charge 32 + H.charge 24 + H.charge 24

end BtcLean.Impl.ISA.Multisig
