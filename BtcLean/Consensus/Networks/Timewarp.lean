import BtcLean.Consensus.HeaderChain.Valid
/-!
  # The earlier BIP94 forms of the header rule

  The BIP94 timewarp check (`time-timewarp-attack`,
  `src/validation.cpp:4186-4195`) is stated in `Header/Timewarp.lean` as
  `HeaderContext.timewarpRule` and is part of the header rule
  `HeaderChainParams.headerRule` itself, so `ValidHeaderChain`,
  `BlockConnects` and `ValidChain` on testnet4 and regtest parameters
  contain it.

  Before that, the check was composed beside the header rule, as
  `HeaderChainParams.headerRuleBip94` (the header rule together with the
  timewarp rule) and `ValidHeaderChainBip94` (the chain predicate built from
  it). This module keeps those two definitions only as that earlier form and
  proves each equal to the main definition on every parameter set
  (`headerRuleBip94_holds_iff`, `validHeaderChainBip94_iff`), because the
  header rule already contains the timewarp conjunct. The theorems that
  related them to the header rule when BIP94 is off remain, now as
  corollaries.

  Checked claims:
  * `HeaderChainParams.headerRuleBip94_holds_iff`: the combined rule holds
    exactly when the header rule holds, on every parameter set.
  * `validHeaderChainBip94_iff`: a header list is valid under the combined
    rule exactly when it is a valid header chain, on every parameter set.
  * `HeaderChainParams.headerRuleBip94_holds_iff_of_not_bip94`,
    `HeaderChainParams.mainnet_headerRuleBip94_holds_iff`,
    `ValidHeaderChainBip94.validHeaderChain`,
    `validHeaderChainBip94_iff_of_not_bip94`,
    `mainnet_validHeaderChainBip94_iff`: the earlier statements, as
    corollaries.
-/

namespace BtcLean.Consensus

namespace HeaderChainParams

/-- The header rule together with the BIP94 timewarp check. Kept only as the
earlier form of the header rule: `headerRule` now contains the timewarp
check, and `headerRuleBip94_holds_iff` proves the two equal. -/
def headerRuleBip94 (P : HeaderChainParams) : Rule (List BlockHeader × BlockHeader) :=
  P.headerRule ⊓
    Rule.contramap (fun input => HeaderContext.onTop input.1 input.2)
      (HeaderContext.timewarpRule P.pow)

/-- The combined rule holds exactly when the header rule holds: the header
rule already contains the timewarp check. -/
theorem headerRuleBip94_holds_iff (P : HeaderChainParams)
    (input : List BlockHeader × BlockHeader) :
    P.headerRuleBip94.Holds input ↔ P.headerRule.Holds input :=
  ⟨fun hr => hr.1, fun hr => ⟨hr, headerRule_timewarp hr⟩⟩

/-- Without `enforce_BIP94` the combined rule holds exactly when the header
rule holds. -/
theorem headerRuleBip94_holds_iff_of_not_bip94 {P : HeaderChainParams}
    (_h : P.pow.enforceBip94 = false) (input : List BlockHeader × BlockHeader) :
    P.headerRuleBip94.Holds input ↔ P.headerRule.Holds input :=
  P.headerRuleBip94_holds_iff input

/-- On mainnet the combined rule holds exactly when the header rule holds. -/
theorem mainnet_headerRuleBip94_holds_iff (input : List BlockHeader × BlockHeader) :
    mainnet.headerRuleBip94.Holds input ↔ mainnet.headerRule.Holds input :=
  headerRuleBip94_holds_iff_of_not_bip94 rfl input

end HeaderChainParams

/-- A tip-first header list that ends in the genesis header, in which every
other header satisfies the header rule and the BIP94 timewarp check against
the headers below it. Kept only as the earlier form of `ValidHeaderChain`,
whose header rule now contains the timewarp check;
`validHeaderChainBip94_iff` proves the two equal. -/
def ValidHeaderChainBip94 (P : HeaderChainParams) : List BlockHeader → Prop
  | [] => False
  | [header] => header = P.genesis
  | header :: parent :: rest =>
    P.headerRuleBip94.Holds (parent :: rest, header) ∧ ValidHeaderChainBip94 P (parent :: rest)

/-- A header list is valid under the header rule with the timewarp check
exactly when it is a valid header chain. -/
theorem validHeaderChainBip94_iff (P : HeaderChainParams) :
    (headers : List BlockHeader) → (ValidHeaderChainBip94 P headers ↔ ValidHeaderChain P headers)
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | header :: parent :: rest => by
    simp only [ValidHeaderChainBip94, ValidHeaderChain,
      HeaderChainParams.headerRuleBip94_holds_iff, validHeaderChainBip94_iff P (parent :: rest)]

/-- A chain valid under the header rule with the timewarp check is a valid
header chain. -/
theorem ValidHeaderChainBip94.validHeaderChain {P : HeaderChainParams} :
    (headers : List BlockHeader) → ValidHeaderChainBip94 P headers → ValidHeaderChain P headers :=
  fun headers => (validHeaderChainBip94_iff P headers).mp

/-- Without `enforce_BIP94`, a header list is valid under the header rule
with the timewarp check exactly when it is a valid header chain. -/
theorem validHeaderChainBip94_iff_of_not_bip94 {P : HeaderChainParams}
    (_h : P.pow.enforceBip94 = false) (headers : List BlockHeader) :
    ValidHeaderChainBip94 P headers ↔ ValidHeaderChain P headers :=
  validHeaderChainBip94_iff P headers

/-- On mainnet, a header list is valid under the header rule with the
timewarp check exactly when it is a valid header chain. -/
theorem mainnet_validHeaderChainBip94_iff (headers : List BlockHeader) :
    ValidHeaderChainBip94 HeaderChainParams.mainnet headers ↔
      ValidHeaderChain HeaderChainParams.mainnet headers :=
  validHeaderChainBip94_iff_of_not_bip94 rfl headers

end BtcLean.Consensus
