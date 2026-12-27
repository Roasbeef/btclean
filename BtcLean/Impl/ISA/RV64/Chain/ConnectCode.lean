import BtcLean.Impl.ISA.BlockImages.BtcdConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.CoinRuntime

/-!
  # The code that connects a block in btcd on RV64

  Checked claims:
  * `ConnectCode.frozen`: the code stays.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code of `checkConnectBlock` and of the functions that it calls. -/
structure ConnectCode (p : Permissions) (m : Memory) : Prop extends CoinCode p m where
  /-- The functions that check a block against the chain. -/
  connect : Linked p BtcdConnectRV64.image m

/-- The code stays. -/
theorem ConnectCode.frozen {p : Permissions} {m heap : Memory} (h : ConnectCode p m)
    (frozen : Frozen p m heap) : ConnectCode p heap := by
  obtain ⟨coins, connect⟩ := h
  have coins := coins.frozen frozen
  rv_transport frozen
  exact ⟨coins, connect⟩

end BtcLean.Impl.ISA.RV64.Chain
