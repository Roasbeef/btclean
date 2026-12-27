import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt

/-!
  # The nodes of a block chain of btcd

  Checked claims:
  * `ChainAt.node`: each node of a chain and its height.
  * `ChainAt.short`: the number of blocks is below 2^31.
  * `ChainAt.differ`: the nodes of a chain are different.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)

variable {G : Program} {S : Given} {a : Word} {l : List BlockHeader}

/-- A node of the chain. Its height is the number of the blocks below it. -/
theorem ChainAt.node (chain : ChainAt G S a l) {k : Nat}
    (lt : k < l.length) : ∃ h, NodeAt G S (back S a k) h (l.length - 1 - k) := by
  have rest := chain.drop lt.le
  rw [List.drop_eq_getElem_cons lt] at rest
  have node := rest.1
  rw [List.length_drop, show l.length - (k + 1) = l.length - 1 - k by omega] at node
  exact ⟨_, node⟩

/-- A chain has fewer than 2^31 blocks. -/
theorem ChainAt.short (chain : ChainAt G S a l) :
    l.length < 2 ^ 31 := by
  cases l with
  | nil => norm_num
  | cons h rest => exact chain.1.low

/-- The nodes of a chain are different. Their heights are. -/
theorem ChainAt.differ (chain : ChainAt G S a l) {j k : Nat}
    (lt : j < k) (le : k < l.length) : back S a j ≠ back S a k := fun same => by
  obtain ⟨_, one⟩ := chain.node (lt.trans le)
  obtain ⟨_, two⟩ := chain.node le
  have eq := (same ▸ one.height).symm.trans two.height
  have := one.low
  have := two.low
  have := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

end BtcLean.Impl.ISA.RV64.Go
