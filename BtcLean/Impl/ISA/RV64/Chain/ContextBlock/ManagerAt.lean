import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.ParamsAt

/-!
  # The manager that ContextualCheckBlock of Core on RV64 reads

  Checked claims:
  * `ManagerAt.frozen`: the facts survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The manager at `c` has the parameters `P` at `a`. -/
structure ManagerAt (p : Permissions) (c a : Word) (P : ChainParams) (m : Memory) : Prop where
  /-- The pointer is never written. -/
  link : Given p 8 (c + 1832#64, 8)
  /-- The pointer leads to the parameters. -/
  chain : readLE m (c + 1832#64) 8 = a
  /-- The parameters. -/
  params : ParamsAt p a P m

variable {p : Permissions} {m heap : Memory} {c a : Word} {P : ChainParams}

/-- The fields survive changes of writable bytes. -/
theorem ManagerAt.frozen (h : ManagerAt p c a P m) (keep : Frozen p m heap) :
    ManagerAt p c a P heap := by
  obtain ⟨link, chain, params⟩ := h
  have ⟨shown, fixed⟩ := link
  have cells := fixed_copy keep fixed
  exact ⟨link, by rv_fact, params.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
