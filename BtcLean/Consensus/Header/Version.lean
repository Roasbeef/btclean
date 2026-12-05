import BtcLean.Consensus.Header.HeaderContext
import BtcLean.Consensus.Rule.Composition
import BtcLean.Consensus.Activation.ScriptFlags
import BtcLean.Consensus.ChainParams
/-!
  # The header version rule

  Bitcoin Core v28.0's `ContextualCheckBlockHeader` rejects a header with
  `bad-version` when its version is below 2 once BIP34 is active, below 3
  once BIP66 is active, or below 4 once BIP65 is active
  (`src/validation.cpp:4202-4208`). The three are buried deployments, and
  `DeploymentActiveAfter(pindexPrev, …)` for a buried deployment is
  `pindexPrev->nHeight + 1 >= DeploymentHeight(dep)`
  (`src/deploymentstatus.h:14-18`): the height the header would have is at
  least the deployment height. `HeaderVersionParams.versionRule` is the
  three minimum-version requirements, each gated with `Rule.atHeight` at its
  deployment height over `HeaderContext.height`, collected with `Rule.all`.

  `CBlockHeader::nVersion` is an `int32_t` (`src/primitives/block.h:25`).
  The model's `BlockHeader.version` is the same four little-endian bytes read
  as a `UInt32`, so `BlockHeader.signedVersion` reads them back as a two's
  complement integer. A version word with the top bit set, such as
  `0xffffffff`, is negative and fails every minimum.

  `HeaderVersionParams.mainnet` holds `CMainParams`' values
  (`src/kernel/chainparams.cpp:92-95`): BIP34 at 227,931, BIP66 at 363,725
  and BIP65 at 388,381. BIP34's height is read from
  `ChainParams.mainnet.bip34Height`, and the last two from
  `ScriptFlagParams.mainnet`, which already holds them for the script flags,
  so each height is written once in the tree. `HeaderVersionParams` is only
  the three heights the rule reads, not a network parameter set: a chain
  parameters structure can build one from its own fields and pass it to
  `versionRule`. The rule trusts the height it is given; heights are not
  authenticated (see `HeaderContext`).

  Checked claims:

  * `HeaderVersionParams.versionRule_holds_iff`: the rule holds exactly when
    Core's `bad-version` condition is false.
  * `HeaderVersionParams.versionRule_holds_of_height_le`: for a fixed
    header, a header accepted at some height is accepted at every lower
    height.
  * `HeaderVersionParams.mainnet_versionRule_holds_of_lt_bip34`,
    `HeaderVersionParams.mainnet_versionRule_holds_iff_bip34`,
    `HeaderVersionParams.mainnet_versionRule_holds_iff_bip66`,
    `HeaderVersionParams.mainnet_versionRule_holds_iff_bip65`: on mainnet,
    any version is accepted below 227,931, and the signed version must be at
    least 2 from there, at least 3 from 363,725, and at least 4 from 388,381.
-/

namespace BtcLean

/-- The header's version field read as Core's signed 32-bit `nVersion`. -/
def BlockHeader.signedVersion (header : BlockHeader) : Int :=
  header.version.toInt32.toInt

end BtcLean

namespace BtcLean.Consensus

/-- The deployment heights Core's version check reads from
`Consensus::Params`. -/
structure HeaderVersionParams where
  /-- The first height at which the version must be at least 2
  (`BIP34Height`). -/
  bip34Height : Nat
  /-- The first height at which the version must be at least 3
  (`BIP66Height`). -/
  bip66Height : Nat
  /-- The first height at which the version must be at least 4
  (`BIP65Height`). -/
  bip65Height : Nat
  deriving DecidableEq

namespace HeaderVersionParams

/-- The header's signed version is at least `minimum`. -/
def minimumVersionRule (minimum : Int) : Rule HeaderContext :=
  Rule.ofDecidable fun ctx => minimum ≤ ctx.header.signedVersion

/-- The rule Core's `bad-version` check enforces
(`src/validation.cpp:4202-4208`): from each deployment height on, the
signed version is at least that deployment's minimum. -/
def versionRule (p : HeaderVersionParams) : Rule HeaderContext :=
  Rule.all
    [(minimumVersionRule 2).atHeight HeaderContext.height p.bip34Height,
      (minimumVersionRule 3).atHeight HeaderContext.height p.bip66Height,
      (minimumVersionRule 4).atHeight HeaderContext.height p.bip65Height]

/-- The version rule holds exactly when Core's rejection condition, a version
below 2 with BIP34 active, below 3 with BIP66 active, or below 4 with BIP65
active, is false. -/
theorem versionRule_holds_iff (p : HeaderVersionParams) (ctx : HeaderContext) :
    p.versionRule.Holds ctx ↔
      ¬ ((ctx.header.signedVersion < 2 ∧ p.bip34Height ≤ ctx.height) ∨
        (ctx.header.signedVersion < 3 ∧ p.bip66Height ≤ ctx.height) ∨
        (ctx.header.signedVersion < 4 ∧ p.bip65Height ≤ ctx.height)) := by
  simp only [versionRule, Rule.all, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Rule.atHeight, Rule.when, Rule.ofDecidable,
    minimumVersionRule]
  constructor
  · rintro ⟨h2, h3, h4⟩ (⟨hv, hh⟩ | ⟨hv, hh⟩ | ⟨hv, hh⟩)
    · exact absurd (h2 hh) (by omega)
    · exact absurd (h3 hh) (by omega)
    · exact absurd (h4 hh) (by omega)
  · intro h
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩ <;> by_contra hv <;>
      exact h (by omega)

/-- If the version rule accepts a header at some height, it accepts the same
header at every lower height. -/
theorem versionRule_holds_of_height_le (p : HeaderVersionParams) {ctx ctx' : HeaderContext}
    (hheader : ctx.header = ctx'.header) (hle : ctx.height ≤ ctx'.height)
    (h : p.versionRule.Holds ctx') : p.versionRule.Holds ctx := by
  rw [versionRule_holds_iff] at h ⊢
  rw [hheader]
  omega

/-- Bitcoin Core v28.0's mainnet heights (`CMainParams`,
`src/kernel/chainparams.cpp:92-95`). BIP34 is the height
`ChainParams.mainnet` holds, and BIP66 and BIP65 are the heights
`ScriptFlagParams.mainnet` already holds. -/
def mainnet : HeaderVersionParams where
  bip34Height := ChainParams.mainnet.bip34Height
  bip66Height := ScriptFlagParams.mainnet.derSigHeight
  bip65Height := ScriptFlagParams.mainnet.checkLockTimeVerifyHeight

/-- On mainnet, below height 227,931 every version is accepted. -/
theorem mainnet_versionRule_holds_of_lt_bip34 {ctx : HeaderContext}
    (h : ctx.height < 227931) : mainnet.versionRule.Holds ctx := by
  rw [versionRule_holds_iff]
  simp only [mainnet, ChainParams.mainnet, ScriptFlagParams.mainnet]
  omega

/-- On mainnet, from height 227,931 below 363,725 a header is accepted
exactly when its signed version is at least 2. -/
theorem mainnet_versionRule_holds_iff_bip34 {ctx : HeaderContext}
    (h₁ : 227931 ≤ ctx.height) (h₂ : ctx.height < 363725) :
    mainnet.versionRule.Holds ctx ↔ 2 ≤ ctx.header.signedVersion := by
  rw [versionRule_holds_iff]
  simp only [mainnet, ChainParams.mainnet, ScriptFlagParams.mainnet]
  omega

/-- On mainnet, from height 363,725 below 388,381 a header is accepted
exactly when its signed version is at least 3. -/
theorem mainnet_versionRule_holds_iff_bip66 {ctx : HeaderContext}
    (h₁ : 363725 ≤ ctx.height) (h₂ : ctx.height < 388381) :
    mainnet.versionRule.Holds ctx ↔ 3 ≤ ctx.header.signedVersion := by
  rw [versionRule_holds_iff]
  simp only [mainnet, ChainParams.mainnet, ScriptFlagParams.mainnet]
  omega

/-- On mainnet, from height 388,381 on a header is accepted exactly when its
signed version is at least 4. -/
theorem mainnet_versionRule_holds_iff_bip65 {ctx : HeaderContext}
    (h : 388381 ≤ ctx.height) :
    mainnet.versionRule.Holds ctx ↔ 4 ≤ ctx.header.signedVersion := by
  rw [versionRule_holds_iff]
  simp only [mainnet, ChainParams.mainnet, ScriptFlagParams.mainnet]
  omega

end HeaderVersionParams

end BtcLean.Consensus
