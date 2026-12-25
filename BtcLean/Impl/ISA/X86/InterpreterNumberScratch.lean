import BtcLean.Impl.ISA.X86.InterpreterMoveCall

/-!
  # The slots of the number writer on x86-64

  CScriptNum::serialize keeps words of its own below the stack pointer of
  EvalScript while it calls the library.

  Checked claims:
  * `Scratch` states where these slots are and what they leave alone.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.X86.CheckSig

/-- The slots of the function are below the stack pointer and hold neither
state nor the listed words. -/
structure Scratch (sl : List (Word × Nat)) (vals : List (Word × Word)) : Prop where
  /-- The slots are low. -/
  low : ∀ o ∈ sl, Lower o ∧ (o.1 + 65760#64).toNat + o.2 ≤ 67616
  /-- They hold no state. -/
  gap : ∀ o ∈ sl, ∀ y ∈ stageSlots, SlotsApart o y
  /-- The library functions do not change them. -/
  spill : ∀ o ∈ sl, SlotsApart (lowSlot 18446744073709551488#64) o
  /-- The listed words are low. -/
  words : ∀ v ∈ vals, Lower (v.1, 8) ∧ (v.1 + 65760#64).toNat + 8 ≤ 67616
  /-- They are elsewhere. -/
  apart : ∀ v ∈ vals, ∀ o ∈ lowSlot 18446744073709551488#64 :: sl, SlotsApart o (v.1, 8)

end BtcLean.Impl.ISA.X86.Interpreter
