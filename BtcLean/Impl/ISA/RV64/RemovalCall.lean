import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.DeletionEntry
import BtcLean.Impl.ISA.RV64.PushEncoding

/-!
  # The addresses of one RV64 removeSignature call

  btcd removes a signature from the script code before it signs. The caller
  chooses the stack pointer, the two slices and the return link.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The addresses of one call. -/
structure Call where
  /-- The base of the 56-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The first byte of the script. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat
  /-- The first byte of the signature. -/
  ptr : Word

/-- The stack area of the call. It covers the frames of both callees, the
frame and the argument slots. -/
def Call.area (c : Call) : StackArea := ⟨c.sp, 128, 96⟩

/-- All linked code of the call. -/
def texts : List (Word × Array (BitVec 8)) :=
  (btcdRV64RemoveSignatureBase, btcdRV64RemoveSignature) :: (Push.texts ++ Deletion.texts)

end BtcLean.Impl.ISA.RV64.Removal
