import BtcLean.Impl.ISA.RV64.DoubleHash
import BtcLean.Impl.ISA.RV64.GoObject
import BtcLean.Impl.ISA.RV64.SeparatorEntry
import BtcLean.Impl.ISA.RV64.ShallowCopy

/-!
  # The addresses of one RV64 calcSignatureHash call

  The caller chooses the stack pointer, the script slice, the transaction, the
  signed index and the return link.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)

/-- The addresses and the index of one call. -/
structure Call where
  /-- The base of the 240-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The first byte of the script code. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat
  /-- The transaction. -/
  tx : Word
  /-- The signed input. -/
  index : Nat

/-- A byte outside the stack below the caller, the frame and the argument
slots. -/
def Call.Off (c : Call) (S : Digest.Service) (x : Word) : Prop :=
  S.depth + 296 ≤ (x - (c.sp - word S.depth)).toNat

end BtcLean.Impl.ISA.RV64.Legacy
