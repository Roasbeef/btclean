import BtcLean.Impl.ISA.BlockImages.BtcdCoinsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSanityRV64
import BtcLean.Impl.ISA.BlockImages.BtcdScriptRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesRV64
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # The code of btcd's functions that change the coins on RV64

  Checked claims:
  * `CoinCode.frozen`: the code stays.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code of the functions that change the coins. -/
structure CoinCode (p : Permissions) (m : Memory) : Prop where
  /-- The jumps to other packages. -/
  jumps : Linked p BtcdJumpsRV64.image m
  /-- The functions for the block index. -/
  reads : Linked p BtcdIndexRV64.image m
  /-- The tokenizer. -/
  sigs : Linked p BtcdSigOpsRV64.image m
  /-- The functions for scripts. -/
  scripts : Linked p BtcdScriptRV64.image m
  /-- The functions for the ids. -/
  merkle : Linked p BtcdMerkleRV64.image m
  /-- The functions for the sizes. -/
  sizes : Linked p BtcdSizesRV64.image m
  /-- The jump to `convTnoptr`. -/
  sanity : Linked p BtcdSanityRV64.image m
  /-- The functions for the coins. -/
  coins : Linked p BtcdCoinsRV64.image m

/-- The code stays. -/
theorem CoinCode.frozen {p : Permissions} {m heap : Memory} (h : CoinCode p m)
    (frozen : Frozen p m heap) :
    CoinCode p heap := by
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coins⟩ := h
  rv_transport frozen
  exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coins⟩

end BtcLean.Impl.ISA.RV64.Chain
