import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Script.Interpreter.Signature

/-!
  # The main stack at OP_CHECKMULTISIG

  The opcode reads a number of keys, the keys, a number of signatures, the
  signatures and one extra item. It can fail at each of these steps. This module
  lists what the stack looks like at the first step that fails, and it says that
  the Script rule fails there too.

  Checked claims:
  * Every stack has one of these shapes.
  * In each shape but the last one the Script rule fails.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Script (Context ExecState ScriptNum.decode ScriptNum.read)
open BtcLean.Script.Interpreter (checkMultiSig readNumber)

/-- The top of the stack is no number that satisfies `good`. -/
def Bad (good : Int → Prop) : List Item → Prop
  | [] => True
  | x :: _ => ∀ n, readNumber x.bytes = .ok n → ¬good n

/-- The item is the number `n` in any encoding that the Script rule accepts. -/
def Reads (x : Item) (n : Nat) : Prop := readNumber x.bytes = .ok (n : Int)

/-- The number has at most four bytes. -/
theorem Reads.decode {x : Item} {n : Nat} (h : Reads x n) :
    ScriptNum.decode x.bytes = n ∧ x.bytes.length ≤ 4 := by
  unfold Reads readNumber at h
  cases eq : ScriptNum.read false 4 x.bytes with
  | none => rw [eq] at h; cases h
  | some k =>
    rw [eq] at h
    unfold ScriptNum.read at eq
    split at eq
    · cases eq
    rw [Bool.false_and, ite_eq_right Bool.false_ne_true] at eq
    cases eq
    exact ⟨Except.ok.inj h, by omega⟩

/-- The shape of a stack before the opcode, with the top item first. The script
has counted `ops` operations. The number of keys is the length of `keys`, and
the number of signatures is the length of `sigs` or `m`. -/
inductive Shape (ops : Nat) : List Item → Prop
  /-- The number of keys is missing or not allowed. -/
  | total {items : List Item} (bad : Bad (fun n => 0 ≤ n ∧ n ≤ 20 ∧ ops + n ≤ 201) items) :
      Shape ops items
  /-- There are too few keys. -/
  | keys {total : Item} {tail : List Item} {n : Nat} (one : Reads total n) (few : n ≤ 20)
      (count : ops + n ≤ 201) (lack : tail.length < n) : Shape ops (total :: tail)
  /-- The number of signatures is missing or not allowed. -/
  | need {total : Item} {keys tail : List Item} (one : Reads total keys.length)
      (few : keys.length ≤ 20) (count : ops + keys.length ≤ 201)
      (bad : Bad (fun n => 0 ≤ n ∧ n ≤ keys.length) tail) : Shape ops (total :: (keys ++ tail))
  /-- There are too few signatures, or the extra item is missing. -/
  | sigs {total need : Item} {keys tail : List Item} {m : Nat} (one : Reads total keys.length)
      (few : keys.length ≤ 20) (count : ops + keys.length ≤ 201) (two : Reads need m)
      (less : m ≤ keys.length) (lack : tail.length ≤ m) :
      Shape ops (total :: (keys ++ need :: tail))
  /-- All operands are there. -/
  | full {total need dummy : Item} {keys sigs rest : List Item} (one : Reads total keys.length)
      (few : keys.length ≤ 20) (count : ops + keys.length ≤ 201) (two : Reads need sigs.length)
      (less : sigs.length ≤ keys.length) :
      Shape ops (total :: (keys ++ need :: (sigs ++ dummy :: rest)))

variable {ops n : Nat} {items tail : List Item} {x : Item} {good : Int → Prop}

/-- A number in its range is a natural number. -/
private theorem reads_or_bad (sub : ∀ n, good n → 0 ≤ n) :
    Bad good items ∨ ∃ x tail n, items = x :: tail ∧ Reads x n ∧ good n := by
  rcases items with _ | ⟨x, tail⟩
  · exact .inl trivial
  by_cases h : ∃ n, readNumber x.bytes = .ok n ∧ good n
  · obtain ⟨n, reads, fine⟩ := h
    refine .inr ⟨x, tail, n.toNat, rfl, ?_, ?_⟩
    · rw [Reads, Int.toNat_of_nonneg (sub n fine)]
      exact reads
    rwa [Int.toNat_of_nonneg (sub n fine)]
  exact .inl fun n reads fine => h ⟨n, reads, fine⟩

/-- Every stack has a shape. -/
theorem Shape.all (ops : Nat) (items : List Item) : Shape ops items := by
  rcases reads_or_bad (items := items) (good := fun n => 0 ≤ n ∧ n ≤ 20 ∧ ops + n ≤ 201)
    fun _ h => h.1 with bad | ⟨total, tail, n, rfl, one, -, few, count⟩
  · exact .total bad
  by_cases lack : tail.length < n
  · exact .keys one (by omega) (by omega) lack
  have size : (tail.take n).length = n := by rw [List.length_take]; omega
  rw [← List.take_append_drop n tail]
  generalize tail.take n = keys at size
  subst size
  rcases reads_or_bad (items := tail.drop keys.length) (good := fun n => 0 ≤ n ∧ n ≤ keys.length)
    fun _ h => h.1 with bad | ⟨need, tail, m, eq, two, -, less⟩
  · exact .need one (by omega) (by omega) bad
  rw [eq]
  by_cases lack : tail.length ≤ m
  · exact .sigs one (by omega) (by omega) two (by omega) lack
  have size : (tail.take m).length = m := by rw [List.length_take]; omega
  obtain ⟨dummy, rest, eq⟩ : ∃ dummy rest, tail.drop m = dummy :: rest :=
    List.exists_cons_of_length_pos (by rw [List.length_drop]; omega)
  rw [← List.take_append_drop m tail, eq]
  generalize tail.take m = sigs at size
  subst size
  exact .full one (by omega) (by omega) two (by omega)

variable {ctx : Context} {st : ExecState}

/-- The Script rule fails without an allowed number of keys. -/
theorem Bad.total_error (bad : Bad (fun n => 0 ≤ n ∧ n ≤ 20 ∧ ops + n ≤ 201) items)
    (stack : st.stack = items.map Item.bytes) (count : st.opCount = ops) :
    ∃ e, checkMultiSig ctx false st = .error e := by
  unfold checkMultiSig
  split
  · exact ⟨_, rfl⟩
  rcases items with _ | ⟨x, tail⟩
  · rw [stack]; exact ⟨_, rfl⟩
  rw [stack, List.map_cons]
  dsimp only
  cases eq : readNumber x.bytes with
  | error e => exact ⟨e, rfl⟩
  | ok n =>
    simp only [bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    split
    · exact ⟨_, rfl⟩
    exact absurd ⟨by omega, by omega, by omega⟩ (bad n eq)

/-- The rule fails after an allowed number of keys if the item below the keys is
missing, if it is no allowed number, or if there are too few items below it. -/
private theorem count_error (one : Reads x n) (few : n ≤ 20) (more : ops + n ≤ 201)
    (stack : st.stack = (x :: tail).map Item.bytes) (count : st.opCount = ops)
    (lack : ∀ y, tail[n]? = some y → ∀ m, readNumber y.bytes = .ok m →
      m < 0 ∨ (n : Int) < m ∨ tail.length ≤ n + m.toNat + 1) :
    ∃ e, checkMultiSig ctx false st = .error e := by
  unfold checkMultiSig
  split
  · exact ⟨_, rfl⟩
  rw [stack, List.map_cons]
  dsimp only
  rw [show readNumber x.bytes = .ok (n : Int) from one]
  simp only [bind, Except.bind, Int.toNat_natCast, count,
    show ¬((n : Int) < 0 ∨ 20 < (n : Int)) by omega, show ¬201 < ops + n by omega, ite_false,
    List.getElem?_cons_succ, List.getElem?_map]
  cases at_ : tail[n]? with
  | none => exact ⟨_, rfl⟩
  | some y =>
    dsimp only [Option.map]
    cases eq : readNumber y.bytes with
    | error e => exact ⟨e, rfl⟩
    | ok m =>
      dsimp only
      split
      · exact ⟨_, rfl⟩
      rw [List.getElem?_eq_none (by have := lack y at_ m eq; omega)]
      exact ⟨_, rfl⟩

/-- The Script rule fails with too few keys. -/
theorem keys_error (one : Reads x n) (few : n ≤ 20) (more : ops + n ≤ 201)
    (lack : tail.length < n) (stack : st.stack = (x :: tail).map Item.bytes)
    (count : st.opCount = ops) : ∃ e, checkMultiSig ctx false st = .error e :=
  count_error one few more stack count fun y at_ => by
    rw [List.getElem?_eq_none (by omega)] at at_
    cases at_

/-- The Script rule fails without an allowed number of signatures. -/
theorem need_error {keys : List Item} (one : Reads x keys.length) (few : keys.length ≤ 20)
    (more : ops + keys.length ≤ 201) (bad : Bad (fun n => 0 ≤ n ∧ n ≤ keys.length) tail)
    (stack : st.stack = (x :: (keys ++ tail)).map Item.bytes) (count : st.opCount = ops) :
    ∃ e, checkMultiSig ctx false st = .error e := by
  refine count_error one few more stack count fun y at_ m eq => ?_
  rcases tail with _ | ⟨z, tail⟩
  · rw [List.append_nil, List.getElem?_eq_none le_rfl] at at_
    cases at_
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at at_
  cases at_
  have := bad m eq
  omega

/-- The Script rule fails with too few signatures and without an extra item. -/
theorem sigs_error {keys : List Item} {need : Item} {m : Nat} (one : Reads x keys.length)
    (few : keys.length ≤ 20) (more : ops + keys.length ≤ 201) (two : Reads need m)
    (lack : tail.length ≤ m) (stack : st.stack = (x :: (keys ++ need :: tail)).map Item.bytes)
    (count : st.opCount = ops) : ∃ e, checkMultiSig ctx false st = .error e := by
  refine count_error one few more stack count fun y at_ k eq => ?_
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at at_
  cases at_
  rw [Reads, eq] at two
  cases two
  refine .inr (.inr ?_)
  rw [List.length_append, List.length_cons]
  omega

end BtcLean.Impl.ISA.Multisig
