import BtcLean.Impl.ISA.X86.OpCheckSigOpcode
import BtcLean.Impl.ISA.X86.OpCheckSigOpened

/-!
  # The heap at a call of the x86-64 CHECKSIG opcode from the engine
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.SigParse (Args)

/-- The runtime accounts for the live memory, the frames and the engine's
objects. The heap has room for one signature check. -/
structure Ready (p : Permissions) (H : GoHeap) (fee shaFee checkFee askFee depth : Nat)
    (live : Word → Prop) (old pair main : Word) (r : Nat → Word) (q : Args)
    (script sig : List UInt8) (m : Memory) : Prop where
  /-- The memory around the call. -/
  around : Shared H depth live old q.vm pair main m
  /-- The type assertion of the hash call has its cached answer. -/
  cached : writerAssert.Cached p H m
  /-- The room of the heap. -/
  room : opcodeCost H fee shaFee checkFee askFee q (cursor pair r) script sig m ≤ H.room m

end BtcLean.Impl.ISA.X86.OpCheckSig
