import BtcLean.Impl.ISA.RV64.Chain.RootFrame
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootCheckRegs
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootSaved

/-!
  # The type `RootStage`

  This type belongs to `RootFrame.lean`:
  the frame of CheckMerkleRoot in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Later rootCost)
open Wide

/-- The function has the root of the transactions `txs` and the flag for equal pairs. -/
structure RootStage (p : Permissions) (H : Heap (UserData p)) (fs : Word) (txs : List Tx)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : RootSaved p fs r m heap
  /-- The registers. -/
  regs : RootCheckRegs r u
  /-- The block. -/
  u3 : u 3 = r 7
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- The changes so far. -/
  step : Since H [] [(r 4 - 4616#64, 4616)] (rootCost txs.length) m heap
  /-- The flag for equal pairs. -/
  mutated : readLE heap (r 4 - 153#64) 1 =
    if (computeMerkleRoot (txs.map Tx.txid)).2 then 1#64 else 0#64

end BtcLean.Impl.ISA.X86.Chain
