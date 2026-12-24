import BtcLean.Impl.ISA.RV64.DeletionState
import BtcLean.Impl.ISA.RV64.GoMove
import BtcLean.Impl.ISA.RV64.GoSliceCall
import BtcLean.Impl.ISA.RV64.PushHeader

/-!
  # The addresses of one RV64 pushEncoding call

  The caller chooses the stack pointer, the signature and the return link.
  This module also lists the linked code and names the bytes that stay with
  the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Push

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The addresses of one call. -/
structure Call where
  /-- The base of the 88-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The first byte of the signature. -/
  src : Word

/-- All linked code of the call. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64PushEncodingBase, btcdRV64PushEncoding),
    (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice),
    (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline),
    (btcdRV64MemmoveBase, btcdRV64Memmove)]

/-- A byte that belongs to the caller. The caller keeps its own link between
the frame and the argument slots. -/
def Call.Spared (c : Call) (x : Word) : Prop :=
  88 ≤ (x - c.sp).toNat ∧ 16 ≤ (x - (c.sp + 96)).toNat

end BtcLean.Impl.ISA.RV64.Push
