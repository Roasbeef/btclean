import BtcLean.Impl.ISA.RV64.CloneCall

/-!
  # The inputs of one RV64 shallowCopyTx call

  An input byte can be read, lies outside the frame and the argument slot and
  belongs to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (rowAt)
open BtcLean.Impl.ISA.Spend.TxRead

/-- A byte that the call reads, or must leave alone. It lies outside the frame
and the argument slot. -/
structure Input (p : Permissions) (H : GoHeap) (c : Call) (m : Memory) (x : Word) : Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It lies outside the frame and the argument slot. -/
  away : 248 ≤ (x - c.sp).toNat
  /-- An allocation leaves it alone. -/
  safe : H.Safe c.sp m x

end BtcLean.Impl.ISA.RV64.Clone
