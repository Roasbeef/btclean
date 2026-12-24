import BtcLean.Impl.ISA.RV64.OpCheckSigShared
import BtcLean.Impl.ISA.RV64.OpCheckSigRun

/-!
  # The heap at a call of the RV64 CHECKSIG opcode from the engine
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The runtime accounts for the live memory, the frames and the engine's
objects. The heap has room for one signature check after both pops. The main
stack then holds `d` items. -/
structure Ready (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call) (live : Word → Prop)
    (old main : Word) (code sig : List UInt8) (d : Nat) (m : Memory) : Prop where
  /-- The memory around the call. -/
  around : Shared H a live old c.vm c.cur.table main m
  /-- The room of the heap. -/
  room : checkCost H S V E a c code sig (storeLE 8 m (c.vm + 296) (word d)) + H.charge 1 ≤
    H.room m

end BtcLean.Impl.ISA.RV64.OpCheckSig
