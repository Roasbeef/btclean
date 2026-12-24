import BtcLean.Impl.ISA.RV64.DeletionCall

/-!
  # The fixed addresses of the RV64 removal loop

  The output buffer has an address only after the allocation. From then on all
  addresses of the loop stay the same. This module also names the ranges that
  the loop writes.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The addresses that stay fixed from the return of the allocation to the
return of the call. -/
structure Site extends Call where
  /-- The first byte of the output buffer. -/
  dst : Word

/-- The code that the loop runs, and the entry of the byte move it calls. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64FindAndDeleteBase, btcdRV64FindAndDelete),
    (btcdRV64ScriptOpEndBase, btcdRV64ScriptOpEnd),
    (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline),
    (btcdRV64MemEqualBase, btcdRV64MemEqual),
    (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline),
    (btcdRV64MemmoveBase, btcdRV64Memmove)]

/-- The ranges that the loop writes. The return link at the frame base and
the argument slots are not among them. -/
def Site.writes (c : Site) (size : Nat) : List (Word × Nat) :=
  [(c.sp - 8, 8), (c.sp + 8, 112), (c.dst, size)]

end BtcLean.Impl.ISA.RV64.Deletion
