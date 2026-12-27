import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Numeral
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
  # The expected start of the coinbase input in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The local script object at `r 2 - 504` has the bytes `script`. -/
structure Expected (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r v : Nat → Word) (m : Memory) (spent : Nat) (script : List UInt8) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The script. -/
  text : TempScript p H (r 2 - 504#64) script (r 2 - 504#64) heap
  /-- The script fits the object. -/
  few : script.length ≤ 28
  /-- So far only the stack and new blocks have changed. -/
  since : Since H [] [room r] spent m heap
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The script. -/
  u24 : u 24 = r 2 - 504#64
  /-- The other registers. -/
  kept : Keeps steady u v

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
