import BtcLean.Impl.ISA.BlockImages.BtcdConnectAMD64
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime

/-!
  # The code that connects a block in btcd on x86-64

  Checked claims:
  * `ConnectCode.frozen`: the code stays.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {m heap : Memory}

/-- The code of `checkConnectBlock` and of the functions that it calls. -/
structure ConnectCode (G : Program) (m : Memory) : Prop extends CoinCode G m where
  /-- The functions that check a block against the chain. -/
  connect : Linked G.p BtcdConnectAMD64.image m

/-- The code stays. -/
theorem ConnectCode.frozen (h : ConnectCode G m) (frozen : Frozen (user G.p) m heap) :
    ConnectCode G heap := by
  obtain ⟨coins, connect⟩ := h
  have coins := coins.frozen frozen
  x_transport frozen
  exact ⟨coins, connect⟩

end BtcLean.Impl.ISA.X86.Chain
