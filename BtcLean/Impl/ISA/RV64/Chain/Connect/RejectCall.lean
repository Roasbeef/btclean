import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
# The calls of the rejections of `ConnectBlock` that print

A rejection writes a message into the log before it sets the state. Some rejections write the state
as a string for that. One rejection also asks for a translated message and reports a fatal error.
The compiler has made one function for each kind of arguments. No result of the functions for the
log has an influence on the checks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The functions. -/
inductive RejectCall where
  /-- `LogPrintf_` without arguments for the format. -/
  | plain
  /-- `LogPrintf_` with two numbers. -/
  | numbers
  /-- `LogPrintf_` with the name of the function. -/
  | name
  /-- `LogPrintf_` with the name of the function and a string. -/
  | nameText
  /-- `LogPrintf_` with the name of the function and two strings. -/
  | nameTexts
  /-- `LogPrintf_` with two strings. -/
  | texts
  /-- `BlockValidationState::ToString`. -/
  | state
  /-- `_`, which translates a message. -/
  | translate
  /-- `FatalError`. -/
  | fatal

/-- The linked address. -/
def RejectCall.base : RejectCall → Word
  | .plain => 0x2d2860#64
  | .numbers => 0x2c8fe6#64
  | .name => 0x2d59d8#64
  | .nameText => 0x2cc0a8#64
  | .nameTexts => 0x2cc440#64
  | .texts => 0x2d0b3e#64
  | .state => 0x11390e#64
  | .translate => 0xb2784#64
  | .fatal => 0x2c63b6#64

/-- The function writes a message and has no result. -/
def RejectCall.writes : RejectCall → Bool
  | .state | .translate | .fatal => false
  | _ => true

/-- There is a string at `a`, of any length. -/
def Stringed {p : Permissions} (H : Heap (Data p)) (a : Word) (m : Memory) : Prop :=
  Shown p.readable 8 (a, 32) ∧ ∃ n bs, StringAt p H a n bs m

/-- What the call reads and where it writes. The strings are the arguments for the format. -/
def RejectCall.Arguments (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (m : Memory) :
    RejectCall → Prop
  | .plain => True
  | .numbers => Shown p.readable 8 (r 16, 8) ∧ Shown p.readable 8 (r 17, 8)
  | .name => True
  | .nameText => Stringed H (r 14) m
  | .nameTexts => Stringed H (r 14) m ∧ Stringed H (r 15) m
  | .texts => Shown p.readable 8 (r 2, 16) ∧ Stringed H (readLE m (r 2) 8) m ∧
      Stringed H (readLE m (r 2 + 8#64) 8) m
  | .state => Owned p.readable p.writable 8 (r 10, 32) ∧ H.Owned m (r 10) 32 ∧
      Apart (r 2 - 16384#64, 16384) (r 10, 32) ∧ Shown p.readable 8 (r 11, 72) ∧
        (∃ n bs, StringAt p H (r 11 + 8#64) n bs m) ∧ ∃ k cs, StringAt p H (r 11 + 40#64) k cs m
  | .translate => Owned p.readable p.writable 8 (r 10, 64) ∧ H.Owned m (r 10) 64 ∧
      Apart (r 2 - 16384#64, 16384) (r 10, 64)
  | .fatal => Owned p.readable p.writable 4 (r 11, 72) ∧ H.Owned m (r 11) 72 ∧
      Apart (r 2 - 16384#64, 16384) (r 11, 72) ∧ readLE m (r 11) 4 = 1#64

end BtcLean.Impl.ISA.RV64.Chain
