import BtcLean.Impl.ISA.RV64.RemovalFrame

/-!
  # The memory facts of one RV64 removeSignature call

  The script and the signature are inputs of the call, and the runtime counts
  the stack area as in use.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The memory facts that hold during the whole call. -/
structure Env (p : Permissions) (H : GoHeap) (c : Call) (code sig : List UInt8) (m : Memory) :
    Prop where
  /-- The runtime's view of the stack. -/
  used : c.area.Used H m
  /-- The stack bound of the goroutine. -/
  guard : Span (c.area.Input p H m) (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE m (c.thread + 16) 8).toNat + 128 ≤ c.sp.toNat
  /-- The script bytes belong to the caller. -/
  script : Span (c.area.Input p H m) c.src code.length
  /-- The script slice holds the script. -/
  bytes : Stored c.src code m
  /-- The signature bytes belong to the caller. -/
  owned : Span (c.area.Input p H m) c.ptr sig.length
  /-- The signature slice holds the signature. -/
  payload : Stored c.ptr sig m
  /-- The processor flag selects the scalar comparison. -/
  flag : c.area.Input p H m vectorFlag ∧ m vectorFlag = 0
  /-- The byte type descriptor. -/
  type : Span (c.area.Input p H m) btcdRV64ByteTypeBase btcdRV64ByteType.size ∧
    Mapped btcdRV64ByteTypeBase btcdRV64ByteType m
  /-- The code. -/
  loaded : ∀ t ∈ texts, Span (H.Safe c.sp m) t.1 t.2.size ∧ Mapped t.1 t.2 m

end BtcLean.Impl.ISA.RV64.Removal
