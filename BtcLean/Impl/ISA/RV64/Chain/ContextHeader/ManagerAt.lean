import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.ParamsAt

/-!
  # The chain state manager of Core on RV64

  The header checks read two fields of `ChainstateManager`: the pointer to the
  parameters of the network and the option for checkpoints. A node with the
  option also rejects forks below its last checkpoint. That is a choice of the
  node and not a rule of the chain, so the proofs treat a node without it.

  Checked claims:
  * `ManagerAt.frozen`: the fields survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The manager at `c` has the parameters `P` at `a` and does not check forks
against checkpoints. -/
structure ManagerAt (p : Permissions) (c a : Word) (P : HeaderChainParams) (m : Memory) : Prop where
  /-- The pointer is never written. -/
  link : Given p 8 (c + 1832#64, 8)
  /-- Neither is the option. -/
  option : Given p 1 (c + 1888#64, 1)
  /-- The pointer leads to the parameters. -/
  chain : readLE m (c + 1832#64) 8 = a
  /-- `checkpoints_enabled` is not set. -/
  plain : readLE m (c + 1888#64) 1 = 0#64
  /-- The parameters. -/
  params : ParamsAt p a P m

variable {p : Permissions} {m heap : Memory} {c a : Word} {P : HeaderChainParams}

/-- The fields survive changes of writable bytes. -/
theorem ManagerAt.frozen (h : ManagerAt p c a P m) (keep : Frozen p m heap) :
    ManagerAt p c a P heap := by
  obtain ⟨link, option, chain, plain, params⟩ := h
  have ⟨shown, fixed⟩ := link
  have ⟨shown', fixed'⟩ := option
  have cells := fixed_copy keep fixed
  have cells' := fixed_copy keep fixed'
  exact ⟨link, option, by rv_fact, by rv_fact, params.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
