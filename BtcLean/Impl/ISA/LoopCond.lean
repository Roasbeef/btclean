import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.LoopCells

/-!
  # The stores of OP_ELSE and OP_ENDIF

  btcd keeps the open conditionals in an array of words. OP_ELSE changes the
  last word and OP_ENDIF makes the slice shorter. This module does not depend on
  the architecture.

  Checked claims:
  * The word of the innermost conditional is 0 or 1 if the branch around it
    runs, and 2 otherwise.
  * After the stores the memory holds the state that the Script rule gives.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState Opcode ScriptError)

variable {j : Job} {v : Visit} {m heap : Memory} {c : Bool} {outer : List Bool}

/-- The address of the word for the innermost conditional. -/
def lastCond (conds : Word) (outer : List Bool) : Word := conds + word (8 * outer.length)

/-- The slice of the open conditionals and its last word. -/
theorem Given.last (h : Given j v m) (shape : v.st.conditions = c :: outer) :
    readLE m (j.pl.vm + 352) 8 = v.conds ∧
      readLE m (j.pl.vm + 360) 8 = word (outer.length + 1) ∧
      outer.length + 1 ≤ v.room ∧ v.room < 2 ^ 60 ∧
      readLE m (lastCond v.conds outer) 8 = condWord c outer := by
  have slice := h.holds.record
  obtain ⟨_, few, small, stack⟩ := h.holds.conditions
  rw [shape] at slice few stack
  exact ⟨slice.1, slice.2.1, few, small, stack.1⟩

/-- The rule for OP_ELSE. -/
theorem else_rule (op : Opcode.ofByte v.op = .opElse) (shape : v.st.conditions = c :: outer) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st =
      .ok { v.st with conditions := (!c) :: outer } := by
  simp only [opcodeRule, op, Script.Interpreter.execute, Script.Interpreter.conditional, shape,
    ite_self]

/-- The rule for OP_ENDIF. -/
theorem endif_rule (op : Opcode.ofByte v.op = .endIf) (shape : v.st.conditions = c :: outer) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st = .ok { v.st with conditions := outer } := by
  simp only [opcodeRule, op, Script.Interpreter.execute, Script.Interpreter.conditional, shape,
    ite_self]

/-- Without an open conditional both opcodes fail. -/
theorem unbalanced_rule (op : Opcode.ofByte v.op = .opElse ∨ Opcode.ofByte v.op = .endIf)
    (shape : v.st.conditions = []) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error .unbalancedConditional := by
  rcases op with op | op <;>
    simp only [opcodeRule, op, Script.Interpreter.execute, Script.Interpreter.conditional, shape,
      ite_self]

/-- OP_ELSE in a branch that runs stores the other value. -/
theorem Given.flip (h : Given j v m) (shape : v.st.conditions = c :: outer) :
    After j v m (.ok { v.st with conditions := (!c) :: outer }) 0
      (storeLE 8 m (lastCond v.conds outer) (condWord (!c) outer)) := by
  obtain ⟨_, _, few, small, _⟩ := h.last shape
  have fits := (h.holds.owned (v.conds, 8 * v.room) (by simp [cells])).read.1
  obtain ⟨spent, same, keep, owned⟩ := h.touched [7] (changed := [(v.conds, 8 * v.room)])
    (fun r mem => ⟨7, by simp, by rw [List.mem_singleton.mp mem]; rfl⟩)
    (.store (width := 8) (off := 8 * outer.length) (.head _) (by omega) rfl _ (condWord (!c) outer))
  refine Given.finish spent (h.holds.rebuild [7] same keep owned
    (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl⟩) (.inr ?_)
    (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl, rfl⟩))
  have slice := h.holds.record
  obtain ⟨_, _, _, stack⟩ := h.holds.conditions
  rw [shape] at slice stack
  have base := (h.holds.owned (j.pl.vm + 352, 24) (by simp [cells, openWords])).read.1
  have field (off : Nat) (inner : off + 8 ≤ 24) := read_part (keep 3 _ rfl (by decide)) base inner
  have zero := field 0 (by decide)
  have eight := field 8 (by decide)
  have sixteen := field 16 (by decide)
  rw [BitVec.add_assoc] at eight sixteen
  rw [show j.pl.vm + 352 + word 0 = j.pl.vm + 352 from BitVec.add_zero _] at zero
  refine ⟨zero.trans slice.1, eight.trans slice.2.1, sixteen.trans slice.2.2, few,
    Scan.read_eight _ _ _, conds_kept (room := outer.length) stack.2 (fun x hit => ?_) le_rfl
      (by dsimp only at fits; omega)⟩
  obtain ⟨o, lt, rfl⟩ := hit.offset
  refine Changes.store (rs := [(lastCond v.conds outer, 8)]) (width := 8) (off := 0) (.head _)
    (by decide) (BitVec.add_zero _).symm m _ _ fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have place := v.conds.isLt
  dsimp only at lt ⊢
  rw [lastCond, word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- In a branch that does not run OP_ELSE changes nothing. -/
theorem Given.unflipped (h : Given j v m) (shape : v.st.conditions = c :: outer)
    (closed : outer.all id = false) :
    After j v m (.ok { v.st with conditions := (!c) :: outer }) 0 m := by
  obtain ⟨spent, same, keep, owned⟩ := h.touched [] (changed := []) (by simp) .refl
  refine Given.finish spent (h.holds.rebuild [] same keep owned
    (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl⟩) (.inr ?_)
    (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl, rfl⟩))
  have slice := h.holds.record
  obtain ⟨_, few, _, stack⟩ := h.holds.conditions
  rw [shape] at slice few stack
  refine ⟨slice.1, slice.2.1, slice.2.2, few, ?_, stack.2⟩
  rw [stack.1, condWord, condWord, closed]
  rfl

/-- OP_ENDIF makes the slice shorter. -/
theorem Given.close (h : Given j v m) (shape : v.st.conditions = c :: outer) :
    After j v m (.ok { v.st with conditions := outer }) 0
      (storeLE 8 m (j.pl.vm + 360) (word outer.length)) := by
  obtain ⟨spent, same, keep, owned⟩ := h.touched [3] (changed := [(j.pl.vm + 352, 24)])
    (fun r mem => ⟨3, by simp, by rw [List.mem_singleton.mp mem]; rfl⟩)
    (.store (width := 8) (off := 8) (.head _) (by decide) (BitVec.add_assoc _ _ _).symm _
      (word outer.length))
  refine Given.finish spent (h.holds.rebuild [3] same keep owned
    (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl⟩) (.inr ?_)
    (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl, rfl⟩))
  have slice := h.holds.record
  obtain ⟨_, few, _, stack⟩ := h.holds.conditions
  rw [shape] at few stack
  have base := (h.holds.owned (v.conds, 8 * v.room) (by simp [cells])).read.1
  have at_ : (cells j.pl v.conds v.room j.ctx.sigVersion)[7]? = some (v.conds, 8 * v.room) := rfl
  have few' : outer.length ≤ v.room := by
    simp only [List.length_cons] at few
    omega
  have still (off : Nat) (miss : off + 8 ≤ 360 ∨ 368 ≤ off) (low : off < 2 ^ 20) :
      readLE (storeLE 8 m (j.pl.vm + 360) (word outer.length)) (j.pl.vm + word off) 8 =
        readLE m (j.pl.vm + word off) 8 :=
    (Segwit.gap_disjoint (b := 360) (c := off) (by omega) (by decide) (by omega)).read_store _ _
  exact ⟨(still 352 (by decide) (by decide)).trans slice.1, Scan.read_eight _ _ _,
    (still 368 (by decide) (by decide)).trans slice.2.2, few',
    conds_kept stack.2 (keep 7 _ at_ (by decide)) few' base⟩

end BtcLean.Impl.ISA.Loop
