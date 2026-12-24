import BtcLean.Impl.ISA.RV64.DoubleHashCall

/-!
  # The inputs of the RV64 double hash

  Such a byte is read by the call, or the call must leave it alone. It lies
  outside the stack below the caller, the result slot and the argument slot.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead
open BtcLean.Serialize

/-- A byte that the call reads, or must leave alone. It lies outside the stack
below the caller, the result slot and the argument slot. -/
structure Input (p : Permissions) (H : GoHeap) (S : Service) (c : Call) (m : Memory) (x : Word) :
    Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It lies outside the ranges that the call writes on the stack. -/
  away : S.depth + 48 ≤ (x - (c.sp - word S.depth)).toNat
  /-- A runtime call leaves it alone. -/
  safe : H.Safe c.sp m x

end BtcLean.Impl.ISA.RV64.Digest
