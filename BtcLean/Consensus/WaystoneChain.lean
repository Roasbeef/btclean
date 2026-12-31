import BtcLean.Consensus.ValidChain

/-!
  # Waystone as a restriction on accepted chains

  Removing Waystone from the chain parameters leaves every other rule
  and the state transition unchanged. In particular the proof uses the
  same spent coins when an input spends an output created in this block.

  Checked claims:
  * `connectBlock_inactive` gives identical results before activation.
  * `connectBlock_withoutWaystone` preserves the entire successor state
    of an accepted block when Waystone is disabled.
  * `checkValidChain_withoutWaystone` gives acceptance under the original
    rules for every chain accepted with the fork.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

variable {pow : PowParams} {p : ChainParams} {s next : ChainState} {b : Block}

/-- A connecting block still connects when the Waystone deployment is removed. -/
theorem BlockConnects.withoutWaystone (h : BlockConnects pow p s b) :
    BlockConnects pow { p with waystoneHeight := none } s b := by
  refine ⟨h.header, h.signet, h.stateless, h.coinbaseHeight, h.finality, h.bip30, h.inputs,
    h.fees, h.sequenceLocks, h.sigOpCost, ?_, h.coinbaseAmount⟩
  obtain ⟨coins, hc, hs⟩ := h.scripts
  exact ⟨coins, hc, ChainParams.scriptsRule_base (p := p) (height := s.height) hs⟩

/-- Disabling Waystone preserves the exact successor of an accepted block. -/
theorem connectBlock_withoutWaystone (h : connectBlock pow p s b = some next) :
    connectBlock pow { p with waystoneHeight := none } s b = some next := by
  rw [connectBlock_eq_some_iff] at h ⊢
  exact ⟨h.1.withoutWaystone, h.2⟩

/-- Before activation, enabling a future deployment changes neither rejection
nor the successor returned for an accepted block. -/
theorem connectBlock_inactive (pow : PowParams) (b : Block)
    (ha : p.waystoneActive s.height = false) :
    connectBlock pow p s b = connectBlock pow { p with waystoneHeight := none } s b := by
  apply Option.ext
  intro t
  rw [connectBlock_eq_some_iff, connectBlock_eq_some_iff]
  refine and_congr_left' ⟨BlockConnects.withoutWaystone, fun h => ?_⟩
  refine ⟨h.header, h.signet, h.stateless, h.coinbaseHeight, h.finality, h.bip30, h.inputs,
    h.fees, h.sequenceLocks, h.sigOpCost, ?_, h.coinbaseAmount⟩
  obtain ⟨coins, hc, hs⟩ := h.scripts
  refine ⟨coins, hc, ?_⟩
  change (p.scriptsRule s.height).Holds (coins, b)
  rw [ChainParams.scriptsRule_inactive ha]
  exact hs

/-- Every connected suffix also connects from the same state without Waystone. -/
theorem BlocksConnect.withoutWaystone {blocks : List Block} (h : BlocksConnect pow p s blocks) :
    BlocksConnect pow { p with waystoneHeight := none } s blocks := by
  induction blocks generalizing s with
  | nil => trivial
  | cons b blocks ih =>
    rw [BlocksConnect] at h ⊢
    exact ⟨h.1.withoutWaystone, ih h.2⟩

/-- Every chain accepted by the fork also passes the original chain checker. -/
theorem checkValidChain_withoutWaystone {blocks : List Block}
    (h : checkValidChain pow p blocks = true) :
    checkValidChain pow { p with waystoneHeight := none } blocks = true := by
  rw [checkValidChain_iff] at h ⊢
  cases blocks with
  | nil => exact h
  | cons genesis blocks =>
    rw [ValidChain] at h ⊢
    exact ⟨h.1, h.2.withoutWaystone⟩

end BtcLean.Consensus
