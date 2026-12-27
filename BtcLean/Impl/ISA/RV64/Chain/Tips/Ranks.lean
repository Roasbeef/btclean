import BtcLean.Impl.ISA.RV64.Chain.Before

/-!
  # The rank of block index entries

  Core orders the candidates for the tip of the active chain by their work, by the number that
  tells when their block arrived, and by their address. This file states the order without the
  memory of the program.

  Checked claims:
  * `Ranks.less_trans`, `Ranks.less_irrefl`, `Ranks.less_total`: it is a strict total order of the
    addresses.
  * `Ranks.less_work`: a later entry in the order does not have less work.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The work and the arrival number of the entries at all addresses. -/
structure Ranks where
  /-- The work of the chain that ends with the entry. -/
  work : Word → Nat
  /-- The arrival number. -/
  turn : Word → Int

namespace Ranks

variable {R : Ranks} {a b c : Word}

/-- The entry `a` comes before the entry `b`: it has less work, or the same work and a later
arrival, or the higher address if all else agrees. -/
def Less (R : Ranks) (a b : Word) : Prop :=
  R.work a < R.work b ∨ R.work a = R.work b ∧
    (R.turn b < R.turn a ∨ R.turn a = R.turn b ∧ b.toNat < a.toNat)

/-- The order can be decided. -/
instance instDecidableLess : Decidable (R.Less a b) := by unfold Less; infer_instance

/-- The order is transitive. -/
theorem less_trans (h : R.Less a b) (k : R.Less b c) : R.Less a c := by
  unfold Less at *
  omega

/-- No entry comes before itself. -/
theorem less_irrefl : ¬R.Less a a := by
  unfold Less
  omega

/-- Two entries cannot both come before the other one. -/
theorem less_asymm (h : R.Less a b) : ¬R.Less b a := fun k => less_irrefl (less_trans h k)

/-- Of two entries at different addresses one comes first. -/
theorem less_total (ne : a ≠ b) : R.Less a b ∨ R.Less b a := by
  have : a.toNat ≠ b.toNat := fun same => ne (BitVec.eq_of_toNat_eq same)
  unfold Less
  omega

/-- If no entry comes first, the entries are the same. -/
theorem less_same (h : ¬R.Less a b) (k : ¬R.Less b a) : a = b :=
  Classical.byContradiction fun ne => (less_total ne).elim h k

/-- A later entry does not have less work. -/
theorem less_work (h : R.Less a b) : R.work a ≤ R.work b := by
  unfold Less at h
  omega

end Ranks

end BtcLean.Impl.ISA.RV64.Chain
