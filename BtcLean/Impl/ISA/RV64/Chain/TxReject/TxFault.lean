import BtcLean.Impl.ISA.RV64.Chain.InlineReason
import BtcLean.Impl.ISA.RV64.Chain.TxFrame

/-!
  # The type `TxFault`

  This type belongs to `TxReject.lean`:
  the rejections of CheckTransaction in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The rejections. -/
inductive TxFault where
  /-- There is no input. -/
  | noInputs
  /-- There is no output. -/
  | noOutputs
  /-- The transaction is too large. -/
  | oversize
  /-- An amount is negative. -/
  | negative
  /-- An amount is too large. -/
  | large
  /-- The sum of the amounts is too large. -/
  | total
  /-- Two inputs spend the same output. -/
  | duplicate
  /-- The script of a coinbase has the wrong size. -/
  | script
  /-- An input spends no output. -/
  | null

namespace TxFault

/-- The offset of the string object with the reason below the stack of the caller. -/
def slot : TxFault → Word
  | duplicate => 184#64
  | _ => 152#64

/-- The register with the address of the short text of the reason. -/
def mark : TxFault → Nat
  | duplicate => 21
  | _ => 9

end TxFault

end BtcLean.Impl.ISA.RV64.Chain
