import BtcLean.Consensus.HeaderChain.Valid
/-!
  # The BIP94 timewarp check

  Bitcoin Core v28.0's `ContextualCheckBlockHeader` has one check that only
  networks with `enforce_BIP94` make, testnet4 and regtest
  (`src/validation.cpp:4186-4195`): a header at a period boundary, whose
  height is a multiple of the difficulty adjustment interval, is rejected
  with `time-timewarp-attack` when its time is earlier than its parent's
  time minus `MAX_TIMEWARP`, 600 seconds (`src/consensus/consensus.h:35`).
  Core makes the comparison in `int64_t`; for unsigned 32-bit times,
  `time < parentTime - 600` fails exactly when
  `parentTime ≤ time + 600` in the natural numbers, which is how
  `HeaderContext.timewarpRule` states it.

  The header rule of `HeaderChain/Rule.lean` (`HeaderChainParams.headerRule`)
  and the chain predicate `ValidHeaderChain` built from it do not contain
  this check. Adding it to `headerRule` would change the statement of
  `HeaderChainParams.headerRule_holds_iff` and of the theorems that unfold
  it, so this module adds it beside them instead:
  `HeaderChainParams.headerRuleBip94` is the header rule together with the
  timewarp rule, and `ValidHeaderChainBip94` is the chain predicate built from
  it. With `enforce_BIP94` clear, as on mainnet, testnet3 and signet, both
  are equivalent to the originals (`headerRuleBip94_holds_iff_of_not_bip94`,
  `validHeaderChainBip94_iff_of_not_bip94`), so nothing proved about
  `ValidHeaderChain` on those networks changes. With it set,
  `ValidHeaderChainBip94` is the stronger predicate and implies
  `ValidHeaderChain` (`ValidHeaderChainBip94.validHeaderChain`), so every
  theorem about `ValidHeaderChain` applies to a testnet4 or regtest chain.

  Checked claims:
  * `HeaderContext.timewarpRule_holds_of_not_bip94`: without
    `enforce_BIP94` the timewarp rule accepts every context.
  * `HeaderContext.timewarpRule_holds_iff`: with it, the rule holds exactly
    when the header is off a period boundary, has no parent, or has a time
    no more than 600 seconds before its parent's.
  * `HeaderChainParams.headerRuleBip94_holds_iff_of_not_bip94`,
    `HeaderChainParams.mainnet_headerRuleBip94_holds_iff`: without
    `enforce_BIP94`, in particular on mainnet, the combined rule is the
    header rule.
  * `ValidHeaderChainBip94.validHeaderChain`: a chain valid under the
    combined rule is a valid header chain.
  * `validHeaderChainBip94_iff_of_not_bip94`,
    `mainnet_validHeaderChainBip94_iff`: without `enforce_BIP94`, in
    particular on mainnet, the two chain predicates agree.
-/

namespace BtcLean.Consensus

/-- The furthest a period's first header may be timestamped before its
parent under BIP94, in seconds (`MAX_TIMEWARP`, `consensus/consensus.h:35`). -/
def maxTimewarp : Nat := 600

namespace HeaderContext

/-- The BIP94 timewarp check (`time-timewarp-attack`,
`validation.cpp:4186-4195`): under `enforce_BIP94`, a header at a period
boundary is timestamped no more than `maxTimewarp` seconds before its
parent. -/
def timewarpRule (p : PowParams) : Rule HeaderContext :=
  Rule.ofDecidable fun ctx =>
    p.enforceBip94 = true → ctx.height % p.interval = 0 →
      ∀ parent ∈ ctx.previous.head?, parent.time.toNat ≤ ctx.header.time.toNat + maxTimewarp

/-- Without `enforce_BIP94` the timewarp rule accepts every context. -/
theorem timewarpRule_holds_of_not_bip94 {p : PowParams} (h : p.enforceBip94 = false)
    (ctx : HeaderContext) : (timewarpRule p).Holds ctx := by
  simp [timewarpRule, Rule.ofDecidable, h]

/-- With `enforce_BIP94`, the timewarp rule holds exactly when the header's
height is not a multiple of the interval, or the context has no parent, or
the parent's time is at most the header's time plus 600 seconds. -/
theorem timewarpRule_holds_iff {p : PowParams} (h : p.enforceBip94 = true)
    (ctx : HeaderContext) :
    (timewarpRule p).Holds ctx ↔
      (ctx.height % p.interval = 0 →
        ∀ parent ∈ ctx.previous.head?, parent.time.toNat ≤ ctx.header.time.toNat + 600) := by
  simp [timewarpRule, Rule.ofDecidable, h, maxTimewarp]

end HeaderContext

namespace HeaderChainParams

/-- The header rule together with the BIP94 timewarp check: the checks of
`AcceptBlockHeader` on a network that may set `enforce_BIP94`. -/
def headerRuleBip94 (P : HeaderChainParams) : Rule (List BlockHeader × BlockHeader) :=
  P.headerRule ⊓
    Rule.contramap (fun input => HeaderContext.onTop input.1 input.2)
      (HeaderContext.timewarpRule P.pow)

/-- Without `enforce_BIP94` the combined rule holds exactly when the header
rule holds. -/
theorem headerRuleBip94_holds_iff_of_not_bip94 {P : HeaderChainParams}
    (h : P.pow.enforceBip94 = false) (input : List BlockHeader × BlockHeader) :
    P.headerRuleBip94.Holds input ↔ P.headerRule.Holds input :=
  ⟨fun hr => hr.1, fun hr => ⟨hr, HeaderContext.timewarpRule_holds_of_not_bip94 h _⟩⟩

/-- On mainnet the combined rule holds exactly when the header rule holds. -/
theorem mainnet_headerRuleBip94_holds_iff (input : List BlockHeader × BlockHeader) :
    mainnet.headerRuleBip94.Holds input ↔ mainnet.headerRule.Holds input :=
  headerRuleBip94_holds_iff_of_not_bip94 rfl input

end HeaderChainParams

/-- A tip-first header list that ends in the genesis header, in which every
other header satisfies the header rule and the BIP94 timewarp check against
the headers below it. -/
def ValidHeaderChainBip94 (P : HeaderChainParams) : List BlockHeader → Prop
  | [] => False
  | [header] => header = P.genesis
  | header :: parent :: rest =>
    P.headerRuleBip94.Holds (parent :: rest, header) ∧ ValidHeaderChainBip94 P (parent :: rest)

/-- A chain valid under the header rule with the timewarp check is a valid
header chain. -/
theorem ValidHeaderChainBip94.validHeaderChain {P : HeaderChainParams} :
    (headers : List BlockHeader) → ValidHeaderChainBip94 P headers → ValidHeaderChain P headers
  | [], h => h
  | [_], h => h
  | _ :: parent :: rest, h =>
    ⟨h.1.1, ValidHeaderChainBip94.validHeaderChain (parent :: rest) h.2⟩

/-- Without `enforce_BIP94`, a header list is valid under the header rule
with the timewarp check exactly when it is a valid header chain. -/
theorem validHeaderChainBip94_iff_of_not_bip94 {P : HeaderChainParams}
    (h : P.pow.enforceBip94 = false) :
    (headers : List BlockHeader) → (ValidHeaderChainBip94 P headers ↔ ValidHeaderChain P headers)
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | header :: parent :: rest => by
    simp only [ValidHeaderChainBip94, ValidHeaderChain,
      HeaderChainParams.headerRuleBip94_holds_iff_of_not_bip94 h,
      validHeaderChainBip94_iff_of_not_bip94 h (parent :: rest)]

/-- On mainnet, a header list is valid under the header rule with the
timewarp check exactly when it is a valid header chain. -/
theorem mainnet_validHeaderChainBip94_iff (headers : List BlockHeader) :
    ValidHeaderChainBip94 HeaderChainParams.mainnet headers ↔
      ValidHeaderChain HeaderChainParams.mainnet headers :=
  validHeaderChainBip94_iff_of_not_bip94 rfl headers

end BtcLean.Consensus
