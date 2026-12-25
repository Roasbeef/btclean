import BtcLean.Impl.ISA.HeapNest
import BtcLean.Impl.ISA.RV64.CoreEvalCheckCall
import BtcLean.Impl.ISA.RV64.CoreEvalMultiMiddleMiddle
import BtcLean.Impl.ISA.RV64.CoreEvalMultiPieces
import BtcLean.Impl.ISA.ScriptStays

/-!
  # The middle of CHECKMULTISIG on RV64

  From the copy of the script code to the last signature check the handler
  does not change the script stack. The proofs of this phase count changes
  from its start. They keep the storage, the copied script code, a bound on
  the changed slots and the values of the spilled registers.

  Checked claims:
  * Steps in the allowed slots and calls that change only allowed ranges
    keep these facts.
  * `Middle.stage`: at the end of the phase the state of the interpreter is
    in place again, with the script code as a temporary block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m heap : Memory} {cell data old out o : Word} {E : EvalCall}
  {mine more rest rs os : List (Word × Nat)} {k j n i cap room outCap : Nat}
  {code last : List UInt8} {rows : List StackRow} {spill other : List (Word × Nat × Word)}

/-- What does not change during the phase. -/
structure Phase (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell : Word) (E : EvalCall) (mine : List (Word × Nat)) (k : Nat)
    (first : Memory) (n : Nat) (old : Word) (room : Nat) (last : List UInt8) (out : Word)
    (outCap : Nat) (rows : List StackRow) : Prop where
  /-- The facts about the call. -/
  fixed : EvalFixed p H lib S base start cell E
  /-- The state of the interpreter at the start of the phase. -/
  stage : Stage H S base start E mine k first n old room last out outCap rows []
  /-- Tapscript has no such opcode. -/
  notTap : E.version ≠ 3#64

/-- The storage functions, the code and the stack of the phase. -/
theorem Phase.ses
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows) :
    Session p H lib S first cell :=
  later h.fixed.ses h.stage.work .refl

/-- The interpreter is mapped during the phase. -/
theorem Phase.linked
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (work : HeapWork H S first m more j) : Linked p m :=
  (h.fixed.linked.work h.fixed.ses h.stage.work).work h.ses work

/-- The body can use its stack range. -/
theorem Phase.area
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows) :
    Room p 65776 1744 0 E.sp := h.fixed.frame.room h.fixed.ses

/-- The header of the script stack can be read. -/
theorem Phase.readVec
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows) :
    Span p.readable E.vec 24 :=
  span_part h.fixed.ses.read h.fixed.inside ⟨_, h.fixed.ses.last⟩

/-- A slot that no step of the middle changes keeps its value. -/
theorem Phase.slot
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E) first m) (still : Still o i) :
    readLE m (E.sp + o) i = readLE first (E.sp + o) i := by
  refine keeps.read
    (fun x lt => h.stage.work.stack.hit (h.fixed.frame.slot o i still.1 _ (hits_offset lt)))
    (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr ⟨?_, fun r mem => ?_⟩))
  · exact ((h.fixed.errApart.mono (E.slot o i still.1))).symm
  · obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    exact (still.2 z own).spots

/-- The header of the script stack keeps its value. -/
theorem Phase.header
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E) first m) :
    readLE m E.vec 8 = out ∧ readLE m (E.vec + 8#64) 8 = out + word (24 * rows.length) := by
  have own : H.Owned first E.vec 24 :=
    h.stage.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, h.fixed.inside⟩
  have clear : Clear (midRanges E) E.vec 24 := Clear.apart (r := (E.vec, 24))
    (List.forall_mem_cons.mpr ⟨h.fixed.errVec.symm, fun r mem =>
      h.fixed.apart.mono (E.slots midSlots_fit r mem)⟩)
  have clear0 : Clear (midRanges E) E.vec 8 := by simpa using clear.field 0 8 (by decide)
  exact ⟨(keeps.read (own.head 8 (by decide)) clear0).trans h.stage.stack.first,
    (keeps.read (own.field 8 8 (by decide)) (clear.field 8 8 (by decide))).trans
      h.stage.stack.last⟩

/-- A constant local variable keeps its value. -/
theorem Phase.constant
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E) first m) {v : Word}
    (still : Still o i) (mem : (o, i, v) ∈ E.cells) : readLE m (E.sp + o) i = v :=
  (h.slot keeps still).trans (h.stage.cells _ mem)

/-- Every element of the stack is an operand of the phase. -/
theorem Phase.operand
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (lt : i < rows.length) :
    Operand p H S first (out + word (24 * i)) rows[i].ptr rows[i].bytes :=
  h.stage.operand h.fixed lt .refl

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
