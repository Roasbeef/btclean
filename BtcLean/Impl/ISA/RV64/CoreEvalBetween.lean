import BtcLean.Impl.ISA.Core.ExecHeld
import BtcLean.Impl.ISA.RV64.CoreEvalLayout
import BtcLean.Impl.ISA.Spend.OpcodeRule

/-!
  # The state of any script between two opcodes on RV64

  `Between` relates the memory of EvalScript to the state of the reference
  interpreter. It covers every part of that state: both stacks, the open
  conditionals, the opcode count, the position and the last code separator.
  For a tapscript it also covers the execution data of the caller.

  Checked claims:
  * `EvalCall.during_closed`: the variable for the first false conditional
    has the value for none if the reference runs the current branch.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (separatorByte)
open BtcLean.Script (ExecState ConditionStack)
open CoreSpend

/-- The local variables of the call `E` that belong to the reference state
`s` and to the layout `L`. The fields of `E` for these variables do not
matter. -/
def EvalCall.during (E : EvalCall) (s : ExecState) (L : Layout) : EvalCall :=
  { E with
    position := s.opcodePosition
    conditions := .ofList s.conditions
    separator := separatorByte s
    altFirst := L.altOut
    altLast := L.altOut + word (24 * L.altRows.length)
    altStop := L.altOut + word (24 * L.altCap) }

/-- The memory between two opcodes when the reference state is `s`. At
least `k` further requests for storage succeed. The call also holds the
blocks `mine`, which it does not touch. -/
structure Between {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (s : ExecState)
    (L : Layout) : Prop where
  /-- The frame, the payload, the main stack and the storage. -/
  stage : Stage H S base start (E.during s L) (L.altBlocks ++ mine) k m s.opCount L.old L.room
    L.last L.out L.cap L.rows []
  /-- The alternative stack. -/
  alt : StackVector m (E.sp + 336#64) L.altOut L.altCap L.altRows
  /-- Its headers are aligned. -/
  altEven : L.altOut.toNat % 8 = 0
  /-- Its elements are short too. -/
  altShort : ∀ row ∈ L.altRows, row.bytes.length ≤ 520
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H E.ranges start m news ∧ ∀ b ∈ L.blocks ++ L.altBlocks, b ∈ news
  /-- The main stack of the reference. -/
  items : stackItems L.rows = s.stack
  /-- The alternative stack of the reference. -/
  altItems : stackItems L.altRows = s.altStack
  /-- The last separator is in the script. -/
  within : separatorByte s ≤ E.code.length
  /-- The execution data of a tapscript. -/
  held : E.version = 3#64 → ExecHeld start m E.exec E.single s

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base start m : Memory}
  {E : EvalCall} {mine : List (Word × Nat)} {k j : Nat} {s : ExecState} {L : Layout}

/-- The test for a closed conditional. -/
theorem EvalCall.during_closed (run : s.conditions.all id = true) :
    (E.during s L).closed = 18446744073709551615#64 :=
  EvalCall.closed_eq ((ConditionStack.allTrue_ofList _).trans run)

/-- Fewer requests are needed than the state allows. -/
theorem Between.fewer (h : Between H S base start E mine (k + j) m s L) :
    Between H S base start E mine k m s L :=
  { h with stage := h.stage.fewer }

/-- The same for any smaller number. -/
theorem Between.less {i : Nat} (h : Between H S base start E mine i m s L) (le : k ≤ i) :
    Between H S base start E mine k m s L :=
  { h with stage := h.stage.less le }

end BtcLean.Impl.ISA.RV64.CoreEval
