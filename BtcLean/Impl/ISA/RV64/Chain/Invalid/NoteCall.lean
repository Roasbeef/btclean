import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # The calls for the log in `InvalidChainFound` of Core on RV64

  `InvalidChainFound` writes two messages into the log, one for the failed block and one for
  the tip. For a message it builds the hexadecimal text of a hash and the text of a time, and
  it computes a logarithm of the work. Then it checks for a long fork.

  A call of the log writes nothing but its stack and the strings that it builds. The check for
  a long fork also changes the warnings of the node and the flag of the initial download.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)

/-- The functions. -/
inductive NoteCall where
  /-- `uint256::GetHex`. -/
  | hex
  /-- `base_uint::getdouble`. -/
  | double
  /-- `log`. -/
  | log
  /-- `FormatISO8601DateTime`. -/
  | time
  /-- `LogPrintf_` with the arguments of these two messages. -/
  | print
  /-- `Chainstate::CheckForkWarningConditions`. -/
  | warn

/-- The linked address. -/
def NoteCall.base : NoteCall → Word
  | .hex => 0x654fa0#64
  | .double => 0x640a8c#64
  | .log => 0x603a0#64
  | .time => 0x630816#64
  | .print => 0x2cb582#64
  | .warn => 0x2d4d14#64

/-- The function writes a string to the place A0. -/
def NoteCall.builds : NoteCall → Bool
  | .hex | .time => true
  | _ => false

/-- There is a string at `a`. -/
def LoggedString (p : Permissions) (H : Heap (Data p)) (a : Word) (m : Memory) : Prop :=
  Shown p.readable 8 (a, 32) ∧ ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt p H a n bs m

/-- The arguments. The `Chainstate` is at `state`. -/
def NoteCall.Arguments (p : Permissions) (H : Heap (Data p)) (state : Word) (r : Nat → Word)
    (m : Memory) : NoteCall → Prop
  | .hex => Shown p.readable 1 (r 11, 32)
  | .double => Shown p.readable 4 (r 10, 32)
  | .log | .time => True
  | .print => LoggedString p H (r 16) m ∧ Shown p.readable 4 (r 17, 4) ∧
      Shown p.readable 8 (r 2, 16) ∧ Shown p.readable 8 (readLE m (r 2) 8, 8) ∧
        LoggedString p H (readLE m (r 2 + 8#64) 8) m
  | .warn => r 10 = state

end BtcLean.Impl.ISA.RV64.Chain
