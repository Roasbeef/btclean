import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.LoopShuffle

/-!
  # OP_PICK and OP_ROLL on the main stack

  Both opcodes pop an index. OP_PICK pushes a copy of the item at the index, and
  OP_ROLL moves that item to the top.

  Checked claims:
  * The rules here are the rules of the interpreter.
  * A function that leaves the items `picked` leaves the result of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (Context Opcode ScriptError)
open BtcLean.Script.Interpreter (pickOrRoll readNumber)

/-- The rule of OP_PICK, and of OP_ROLL if the flag is set. -/
def pickRule (roll : Bool) : StackRule := fun _ stack =>
  match stack with
  | x :: y :: rest => do
    let n ← readNumber x
    if n < 0 then .error .invalidStackOperation else
    match (y :: rest)[n.toNat]? with
    | none => .error .invalidStackOperation
    | some item => .ok (item :: (if roll then (y :: rest).eraseIdx n.toNat else y :: rest))
  | _ => .error .invalidStackOperation

/-- They are the rules of the interpreter. -/
theorem pick_rules (ctx : Context) :
    OnStack ctx 121 (pickRule false) ∧ OnStack ctx 122 (pickRule true) := by
  have same (roll : Bool) (data : List UInt8) (st : BtcLean.Script.ExecState) :
      pickOrRoll roll st = (pickRule roll data st.stack).map fun s => { st with stack := s } := by
    unfold pickOrRoll pickRule
    rcases st.stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · rfl
    · rfl
    simp only
    cases readNumber x with
    | error e => rfl
    | ok n =>
      simp only [bind, Except.bind]
      split_ifs
      · rfl
      all_goals cases (y :: rest)[n.toNat]? <;> rfl
  exact ⟨⟨rfl, fun data _ st => same false data st⟩, rfl, fun data _ st => same true data st⟩

/-- The items after OP_PICK or OP_ROLL. -/
def picked (roll : Bool) : List Item → Option (List Item)
  | [] => none
  | x :: rest => match readNumber x.bytes with
    | .ok n => (StackMoves.nip n rest).map fun r => r.1 :: (if roll then r.2 else rest)
    | .error _ => none

/-- They are what the rule leaves. -/
theorem picked_rule (roll : Bool) (data : List UInt8) (items : List Item) :
    (pickRule roll data (items.map Item.bytes)).toOption =
      (picked roll items).map (List.map Item.bytes) := by
  rcases items with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · unfold picked pickRule
    cases eq : readNumber x.bytes with
    | error e => simp [eq, Except.toOption]
    | ok n => simp [eq, StackMoves.nip, Except.toOption]
  simp only [picked, pickRule, List.map_cons]
  cases eq : readNumber x.bytes with
  | error e => rfl
  | ok n =>
    simp only [bind, Except.bind, StackMoves.nip]
    rw [← List.map_cons (f := Item.bytes), List.getElem?_map]
    split_ifs
    · rfl
    all_goals cases (y :: rest)[n.toNat]? <;>
      simp [Except.toOption, ← List.map_cons, List.eraseIdx_map]

/-- They were on the stack before. -/
theorem picked_mem {roll : Bool} {items ys : List Item} (h : picked roll items = some ys) :
    ∀ y ∈ ys, y ∈ items := by
  cases items with
  | nil => cases h
  | cons x rest =>
    unfold picked at h
    dsimp only at h
    cases eq : readNumber x.bytes with
    | error e => rw [eq] at h; cases h
    | ok n =>
      rw [eq] at h
      obtain ⟨⟨z, zs⟩, at_, rfl⟩ := Option.map_eq_some_iff.mp h
      have ⟨one, all⟩ := StackMoves.nip_mem at_
      intro y mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .tail _ one
      cases roll with
      | true => exact .tail _ (all y mem)
      | false => exact .tail _ mem

/-- The items after a pop of the index, in terms of the other items. -/
theorem picked_cons {roll : Bool} {x : Item} {rest : List Item} {n : Int}
    (eq : readNumber x.bytes = .ok n) : picked roll (x :: rest) =
      (StackMoves.nip n rest).map fun r => r.1 :: (if roll then r.2 else rest) := by
  simp only [picked, eq]

/-- OP_ROLL leaves what RollN leaves. -/
theorem picked_roll {x : Item} {rest : List Item} {n : Int} (eq : readNumber x.bytes = .ok n) :
    picked true (x :: rest) = StackMoves.moves n 1 rest := by
  rw [picked_cons eq]
  simp only [StackMoves.moves]
  cases StackMoves.nip n rest <;> rfl

/-- Without a number there is no result. -/
theorem picked_bad {roll : Bool} {items : List Item}
    (bad : ∀ x rest n, items = x :: rest → readNumber x.bytes ≠ .ok n) :
    picked roll items = none := by
  cases items with
  | nil => rfl
  | cons x rest =>
    unfold picked
    dsimp only
    cases eq : readNumber x.bytes with
    | error e => rfl
    | ok n => exact absurd eq (bad x rest n rfl)

/-- The low half of the word of a small number. -/
theorem low_index {n : Int} (small : n.natAbs < 2 ^ 31) :
    ((BitVec.ofInt 64 n).truncate 32).toInt = n := by
  rw [show (BitVec.ofInt 64 n).truncate 32 = BitVec.ofInt 32 n from BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega)]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

/-- The low half gives the word back. -/
theorem wide_index {n : Int} (small : n.natAbs < 2 ^ 31) :
    ((BitVec.ofInt 64 n).truncate 32).signExtend 64 = BitVec.ofInt 64 n := by
  rw [BitVec.signExtend, low_index small]

end BtcLean.Impl.ISA.Loop
