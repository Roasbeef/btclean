import BtcLean.Consensus.ChainParams
import BtcLean.Impl.ISA.RV64.Chain.FlagParamsAt
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# The parameters of the network that `ConnectBlock` reads

Checked claims:

* `RulesAt.frozen`: the parameters survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {a : Word} {t : FlagTree} {m heap : Memory}

/-- The parameters of the main network at `a`. The exceptions for the script flags are in the
tree `t`. -/
structure RulesAt (p : Permissions) (a : Word) (t : FlagTree) (m : Memory) : Prop where
  /-- The parameters for the script flags. -/
  flags : FlagParamsAt p a ChainParams.mainnet.scriptFlags t m
  /-- The other fields. -/
  given : Given p 8 (a, 136)
  /-- The hash of the genesis block. -/
  genesis : Spells a ChainParams.mainnet.genesis.header.hash.bytes m
  /-- The number of blocks between two halvings of the subsidy. -/
  interval : readLE m (a + 32#64) 4 = BitVec.ofNat 64 ChainParams.mainnet.subsidyHalvingInterval
  /-- The first height for BIP34. -/
  height : readLE m (a + 88#64) 4 = BitVec.ofNat 64 ChainParams.mainnet.bip34Height
  /-- The hash of the block at this height. -/
  hash : Spells (a + 92#64) ChainParams.mainnet.bip34Hash.bytes m

/-- The parameters survive changes of writable bytes. -/
theorem RulesAt.frozen (h : RulesAt p a t m) (same : Frozen p m heap) : RulesAt p a t heap := by
  obtain ⟨flags, given, genesis, interval, height, hash⟩ := h
  have copy := fixed_copy same given.2
  have size (x : Hash256) : x.bytes.length = 32 := x.length_val
  refine ⟨flags.frozen same, given, fun i lt => ?_, by rv_fact, by rv_fact, fun i lt => ?_⟩
  · exact (copy i (by rw [size] at lt; omega)).trans (genesis i lt)
  · refine .trans ?_ (hash i lt)
    rw [size] at lt
    have := copy (92 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

end BtcLean.Impl.ISA.RV64.Chain
