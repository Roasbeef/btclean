import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # The calls for the log in `AcceptBlockHeader` of Core on RV64

  `AcceptBlockHeader` writes messages into the log. Before a message it asks the log if
  someone wants to read it, and builds strings. It also asks if the node is still in its
  initial download, because then the last message has another level. No result of these
  functions has an influence on the checks.

  All calls pass the name of the function and of the source file. The format of a message is
  one of the texts that the binary has at a fixed address.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The functions. -/
inductive LogCall where
  /-- `LogInstance`. -/
  | log
  /-- `BCLog::Logger::WillLogCategoryLevel`. -/
  | level
  /-- `LogAcceptCategory`. -/
  | accept
  /-- `ChainstateManager::IsInitialBlockDownload`. -/
  | download
  /-- `LogPrintf_` with one string. -/
  | one
  /-- `LogPrintf_` with an array of characters and a string. -/
  | named
  /-- `LogPrintf_` with two strings. -/
  | two
  /-- `LogPrintf_` with an array of characters and two strings. The compiler has moved some
  arguments into the function. -/
  | three
  /-- `BlockValidationState::ToString`. -/
  | state
  /-- `tinyformat::format` with a string and a number. -/
  | header

/-- The linked address. -/
def LogCall.base : LogCall → Word
  | .log => 0x60b394#64
  | .level => 0x60b6c0#64
  | .accept => 0x2c26c2#64
  | .download => 0x2d3bdc#64
  | .one => 0x2cf020#64
  | .named => 0x2cb1d4#64
  | .two => 0x2d0b3e#64
  | .three => 0x2cae26#64
  | .state => 0x11390e#64
  | .header => 0xb69c4#64

/-- The function writes a string to the place A0. -/
def LogCall.builds : LogCall → Bool
  | .state | .header => true
  | _ => false

/-- There is a string at `a`. -/
def Printable (p : Permissions) (H : Heap (Data p)) (a : Word) (m : Memory) : Prop :=
  Shown p.readable 8 (a, 32) ∧ ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt p H a n bs m

/-- The names of the function and of the file. -/
def Names (r : Nat → Word) : Prop :=
  r 10 = 17#64 ∧ r 11 = 0x937950#64 ∧ r 12 = 14#64 ∧ r 13 = 0x936ab0#64

/-- The arguments. The log is at `log` and the `ChainstateManager` at `c`. -/
def LogCall.Arguments (p : Permissions) (H : Heap (Data p)) (log c : Word) (r : Nat → Word)
    (m : Memory) : LogCall → Prop
  | .log => True
  | .level => r 10 = log ∧ r 11 = 0x200000#64 ∧ r 12 = 1#64
  | .accept => r 10 = 0x200000#64 ∧ r 11 = 1#64
  | .download => r 10 = c
  | .one => Names r ∧ r 17 = 0x9b48b0#64 ∧ Shown p.readable 8 (r 2, 8) ∧
      Printable p H (readLE m (r 2) 8) m
  | .named => Names r ∧ (r 17 = 0x939aa8#64 ∨ r 17 = 0x939c40#64) ∧
      Shown p.readable 8 (r 2, 16) ∧ readLE m (r 2) 8 = 0x937950#64 ∧
      Printable p H (readLE m (r 2 + 8#64) 8) m
  | .two => Names r ∧ (r 17 = 0x939af8#64 ∨ r 17 = 0x939b38#64) ∧ Shown p.readable 8 (r 2, 16) ∧
      Printable p H (readLE m (r 2) 8) m ∧ Printable p H (readLE m (r 2 + 8#64) 8) m
  | .three => Names r ∧ (r 15 = 0x939ac8#64 ∨ r 15 = 0x939b70#64) ∧ Printable p H (r 16) m ∧
      Printable p H (r 17) m
  | .state => Shown p.readable 8 (r 11, 72) ∧ ∃ n k bs cs, n + 1 ≤ 57344 ∧ k + 1 ≤ 57344 ∧
      StringAt p H (r 11 + 8#64) n bs m ∧ StringAt p H (r 11 + 40#64) k cs m
  | .header => (r 11 = 0x939ca8#64 ∧ Constant p coreRV64IndexTextsBase coreRV64IndexTexts m) ∧
      Printable p H (r 12) m ∧ Shown p.readable 4 (r 13, 4)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
