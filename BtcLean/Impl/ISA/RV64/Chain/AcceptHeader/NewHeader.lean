import BtcLean.Impl.ISA.RV64.Chain.ContextualCheckBlockHeader
import BtcLean.Impl.ISA.RV64.Chain.HeaderIndex

/-!
  # The checks that a new header passes in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `NewHeader.headerRule`: the header satisfies the header rule of the specification on top of
    the branch of the previous header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The index `I` in the memory `m` does not have the header `x`, and `x` has passed all checks on
top of the header in the node `y`. The clock may show the seconds that satisfy `shows`. -/
structure NewHeader (P : HeaderChainParams) (I : HeaderIndex) (x : BlockHeader)
    (shows : Nat → Prop) (m : Memory) (y : Word) : Prop where
  /-- The header is new. -/
  new : ¬I.Has x.hash
  /-- The index has the previous header. -/
  mem : y ∈ I.nodes
  /-- Its hash. -/
  named : I.name y = x.prevBlockHash
  /-- The previous block has not failed. -/
  clean : readLE m (y + 128#64) 4 &&& 96#64 = 0#64
  /-- The proof of work. -/
  work : P.pow.checkProofOfWork x.hash x.bits = true
  /-- The rules for the place in the chain. -/
  rules : ContextRules P (I.branch y).headers x
  /-- The time is not too far after the clock. -/
  time : ∃ now, shows now ∧ futureTimeRule.Holds (now, x)

variable {P : HeaderChainParams} {I : HeaderIndex} {x : BlockHeader} {shows : Nat → Prop}
  {m : Memory} {y : Word}

/-- The header satisfies the header rule on top of the branch of the previous header. -/
theorem NewHeader.headerRule (h : NewHeader P I x shows m y) :
    P.headerRule.Holds ((I.branch y).headers, x) := by
  have link : HeaderChainParams.linkRule.Holds ((I.branch y).headers, x) :=
    (HeaderChainParams.linkRule_holds_iff _ _).mpr
      ⟨I.head y, (I.below y).headers, rfl, h.named.symm⟩
  simp only [HeaderChainParams.headerRule, Rule.all, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  exact ⟨link, (P.pow.checkProofOfWork_iff _ _).mp h.work, h.rules.1, h.rules.2⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
