import BtcLean.Impl.ISA.RV64.Chain.Step.Advanced
import BtcLean.Impl.ISA.RV64.Chain.Step.ForkPath
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPoint

/-!
  # The result of a step of Core's chain activation
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The step has left the common part of the active chain and the branch `bs`, and it has connected
blocks of the branch up to the length `n`. The old tip was `t`, and the flag for a failed block was
`f`. If there is an entry `bad`, its block has failed. -/
structure Stepped (K : ChainPlace) (bs : Branch) (fits : List Word → Word → Prop) (V : ChainView)
    (t f : Word) (a n : Nat) (bad : Option Word) (S : StepPoint) : Prop where
  /-- The common part of the two chains. -/
  common : Common V.active bs a
  /-- The active chain and the candidates. -/
  advanced : Advanced K bs fits V a n bad S.view
  /-- If no block has failed, the new tip is the best candidate, or it has more work than the old
  tip. -/
  goal : bad = none → n = bs.length ∨
    ∃ e, bs.path[n - 1]? = some e ∧ K.tree.ranks.work t < K.tree.ranks.work e
  /-- The flag tells whether a block has failed. -/
  flag : S.flag = if bad = none then f else 1#64

end BtcLean.Impl.ISA.RV64.Chain
