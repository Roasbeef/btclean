import BtcLean.Impl.ISA.RV64.GoSlice
import BtcLean.Impl.ISA.RV64.DeletionSite
import BtcLean.Impl.ISA.RV64.NextSuccessAccess

/-!
  # The addresses of one RV64 removeOpcodeRaw call

  The caller chooses the stack pointer, the script slice and the return link.
  This module also lists the linked code and the ranges that a loop step
  writes.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)

set_option maxRecDepth 32768

/-- The addresses that the caller chooses for one call. -/
structure Call where
  /-- The base of the 192-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link of the call. -/
  back : Word
  /-- The first byte of the script. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat

/-- The code that the loop runs, and the entries of the byte move and the
allocation. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw),
    (btcdRV64NextBase, btcdRV64Next),
    (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline),
    (btcdRV64MemmoveBase, btcdRV64Memmove),
    (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice)]

/-- The ranges that a loop step writes in the stack area: the link slot of the
tokenizer and the locals. The return link and the arguments are not among
them. -/
def Call.writes (c : Call) : List (Word × Nat) := [(c.sp - 104, 8), (c.sp + 8, 184)]

end BtcLean.Impl.ISA.RV64.Separators
