import BtcLean.Impl.ISA.RV64.WireBorrow
import BtcLean.Impl.ISA.RV64.WireDefer
import BtcLean.Impl.ISA.RV64.WireTexts
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.WireImages

/-!
  # What WriteVarBytes and WriteTxOut assume on RV64

  Both writers get a buffer like BtcEncode does. They only need their own code
  in addition.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The two writers and their deferred functions. -/
def writerTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64WriteVarBytesDeferBase, btcdRV64WriteVarBytesDefer),
    (btcdRV64WriteTxOutBase, btcdRV64WriteTxOut),
    (btcdRV64WriteTxOutDeferBase, btcdRV64WriteTxOutDefer)]

/-- The code is loaded, and the library serves the calls with `d` bytes of
stack. -/
structure Writers (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code of the writers and of their deferred functions. -/
  writers : ∀ t ∈ writerTexts, Linked p I start t
  /-- The code of the routines that they call. -/
  code : ∀ t ∈ texts, Linked p I start t
  /-- The code that gets a buffer. -/
  borrow : ∀ t ∈ borrowTexts, Linked p I start t
  /-- The code that gives the buffer back. -/
  defer : ∀ t ∈ deferTexts, Linked p I start t
  /-- The methods of the digest. -/
  calls : ShaWrites p lib H d fee
  /-- The pool of buffers. -/
  pool : Pool p lib H d
  /-- The descriptor of the element type. -/
  byte : Constant p I start (btcdRV64ByteTypeBase, btcdRV64ByteType)
  /-- The variable that holds the channel. -/
  cell : Span (fun x => p.readable x ∧ I x) btcdRV64BinarySerializer 8

end BtcLean.Impl.ISA.RV64.Wire
