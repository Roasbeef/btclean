import BtcLean.Block.Chain
import BtcLean.Consensus.HeaderChain.Params
import BtcLean.Consensus.Header.Contextual
import BtcLean.Consensus.Header.Timewarp
import BtcLean.Consensus.Pow.DifficultyContext
/-!
  # The header acceptance rule

  Bitcoin Core v28.0 accepts a header onto its header tree in
  `AcceptBlockHeader` (`src/validation.cpp:4280-4370`). Apart from the
  duplicate lookup, which is a cache, the checks are: `CheckBlockHeader`
  (lines 3909-3916, `high-hash`: the proof of work); the parent is known
  (`prev-blk-not-found`, line 4307) and not marked invalid (`bad-prevblk`,
  lines 4312 and 4353); and `ContextualCheckBlockHeader` (lines 4159-4211:
  `bad-diffbits`, `time-too-old`, `time-timewarp-attack`, `time-too-new`,
  `bad-version`).

  `HeaderChainParams.headerRule` is that rule over a tip-first list of
  previous headers and a new header. It requires:

  * the new header's `prevBlockHash` is the hash of the head of the list
    (`prev-blk-not-found` is the parent's absence; here the parent is the
    head of the list);
  * `proofOfWorkRule` (`high-hash`);
  * the contextual chain rule `HeaderContext.chainRule`, with its
    `requiredBits` parameter instantiated by `getNextWorkRequired`
    (`bad-diffbits`), the time after the median time past (`time-too-old`),
    and the version rule (`bad-version`);
  * the BIP94 timewarp check `HeaderContext.timewarpRule`
    (`time-timewarp-attack`, `Header/Timewarp.lean`), which accepts every
    header when `enforceBip94` is clear, as on mainnet, testnet3 and
    signet, and on testnet4 and regtest bounds how far before its parent a
    period's first header may be timestamped.

  `bad-prevblk` is the requirement that the list itself is valid, which
  `ValidHeaderChain` (`HeaderChain/Valid.lean`) adds by applying this rule to
  every header of the list. The local-clock rule `time-too-new` stays
  separate, as in `Header/Timestamp.lean`: it is not a property of the
  chain. The checkpoint check and `too-little-chainwork` are local policy
  and are not modelled.

  ## Heights

  The header placed on top of a list `previous` gets height
  `previous.length`: on a list that ends in the genesis header, genesis has
  height 0 and the head of `previous` has height `previous.length - 1`.
  `HeaderContext.onTop` builds the header context with that height.

  The two leaves name heights differently. `HeaderContext.height` is the
  height of the header being validated, Core's `pindexPrev->nHeight + 1`.
  `DifficultyContext.prevHeight` is the height of the head of the previous
  list, Core's `pindexPrev->nHeight`. `HeaderContext.toDifficultyContext`
  and `DifficultyContext.toHeaderContext` convert between them by
  subtracting and adding one, and they are inverse on nonempty lists
  (`toHeaderContext_toDifficultyContext`, and its converse for a positive
  height). Under the reading above both agree: `prevHeight + 1` is
  `previous.length`, the boundary test `getNextWorkRequired` makes on
  `prevHeight + 1` is the test on the new header's height, and that height
  is the one `permittedDifficultyTransition` and the version rule read
  (`onTop_prevHeight_add_one`).

  ## Required bits

  `getNextWorkRequired` returns `none` when the list holds too few headers;
  `chainRule` takes a total function to `UInt32`. `requiredBits` maps `none`
  to the bitwise complement of the header's own bits, which the header can
  never carry, so the bits rule rejects in exactly the cases
  `getNextWorkRequired` cannot decide. `bitsRule_requiredBits_holds_iff`
  states that the instantiated bits rule is exactly
  `PowParams.requiredBitsRule` on the converted context.

  Checked claims:

  * `DifficultyContext.toHeaderContext_toDifficultyContext`,
    `HeaderContext.toDifficultyContext_toHeaderContext`: the two context
    conversions are inverse, the second for a positive height.
  * `HeaderContext.onTop_prevHeight_add_one`: for a nonempty previous list,
    the previous height of the converted context plus one is the height of
    the header on top, which is the length of the list.
  * `HeaderChainParams.bitsRule_requiredBits_holds_iff`: the bits rule with
    `requiredBits` holds exactly when the required-bits rule of the
    proof-of-work leaf holds on the converted context.
  * `HeaderChainParams.headerRule_holds_iff`: the header rule holds exactly
    when the header extends the head of the list, its proof of work holds,
    its bits are `getNextWorkRequired` of the list at the head's height, its
    time is after the list's median time past, the version rule holds at
    height `previous.length`, and under BIP94 a header at a period boundary
    is timestamped at most 600 seconds before its parent.
  * `HeaderChainParams.headerRule_link`, `headerRule_proofOfWork`,
    `headerRule_requiredBits`, `headerRule_medianTimePast`,
    `headerRule_version`, `headerRule_timewarp`: each conjunct of the
    header rule, by name, so that proofs do not read the conjunction by
    position.
  * `HeaderChainParams.headerRule_holds_iff_of_not_bip94`: without
    `enforce_BIP94`, as on mainnet, the header rule holds exactly when the
    first five conjuncts hold; the timewarp conjunct is then trivially true.
-/

namespace BtcLean.Consensus

/-! ## Contexts -/

/-- The header context of `header` placed on top of the tip-first list
`previous`: its height is the length of the list. -/
def HeaderContext.onTop (previous : List BlockHeader) (header : BlockHeader) : HeaderContext :=
  ⟨previous.length, previous, header⟩

/-- A header context as the required-bits rule reads it: the previous height
is one less than the header's height. -/
def HeaderContext.toDifficultyContext (ctx : HeaderContext) : DifficultyContext :=
  ⟨ctx.height - 1, ctx.previous, ctx.header⟩

/-- A difficulty context as the contextual header rules read it: the
header's height is one more than the previous height. -/
def DifficultyContext.toHeaderContext (ctx : DifficultyContext) : HeaderContext :=
  ⟨ctx.prevHeight + 1, ctx.prevHeaders, ctx.header⟩

/-- Converting a difficulty context to a header context and back gives the
same difficulty context. -/
theorem DifficultyContext.toHeaderContext_toDifficultyContext (ctx : DifficultyContext) :
    ctx.toHeaderContext.toDifficultyContext = ctx := by
  cases ctx
  simp [toHeaderContext, HeaderContext.toDifficultyContext]

/-- Converting a header context of positive height to a difficulty context
and back gives the same header context. -/
theorem HeaderContext.toDifficultyContext_toHeaderContext {ctx : HeaderContext}
    (h : ctx.height ≠ 0) : ctx.toDifficultyContext.toHeaderContext = ctx := by
  obtain ⟨height, previous, header⟩ := ctx
  change height ≠ 0 at h
  change (⟨height - 1 + 1, previous, header⟩ : HeaderContext) = ⟨height, previous, header⟩
  congr 1
  omega

/-- For a nonempty previous list, the previous height of the converted
context plus one is the height of the header on top, the length of the
list. -/
theorem HeaderContext.onTop_prevHeight_add_one {previous : List BlockHeader}
    (hne : previous ≠ []) (header : BlockHeader) :
    (onTop previous header).toDifficultyContext.prevHeight + 1 = (onTop previous header).height ∧
      (onTop previous header).height = previous.length := by
  have := List.length_pos_iff.mpr hne
  refine ⟨?_, rfl⟩
  change previous.length - 1 + 1 = previous.length
  omega

namespace HeaderChainParams

/-! ## The required bits -/

/-- The bits `getNextWorkRequired` computes for a header context, read at
the previous height `height - 1`; when it cannot decide, the complement of
the header's own bits, which the bits rule then rejects. -/
def requiredBits (P : HeaderChainParams) (ctx : HeaderContext) : UInt32 :=
  (P.pow.getNextWorkRequired (ctx.height - 1) ctx.previous ctx.header.time).getD
    (~~~ctx.header.bits)

private theorem ne_complement (x : UInt32) : x ≠ ~~~x := by
  intro h
  have := congrArg UInt32.toNat h
  have hx := x.toNat_lt
  rw [UInt32.toNat_not] at this
  simp only [UInt32.size] at this hx
  omega

/-- The bits rule with `requiredBits` holds exactly when the required-bits
rule of the proof-of-work leaf holds on the converted context:
`getNextWorkRequired` returns the header's bits. -/
theorem bitsRule_requiredBits_holds_iff (P : HeaderChainParams) (ctx : HeaderContext) :
    (HeaderContext.bitsRule P.requiredBits).Holds ctx ↔
      P.pow.requiredBitsRule.Holds ctx.toDifficultyContext := by
  simp only [HeaderContext.bitsRule, PowParams.requiredBitsRule, Rule.ofDecidable, requiredBits,
    HeaderContext.toDifficultyContext]
  cases P.pow.getNextWorkRequired (ctx.height - 1) ctx.previous ctx.header.time with
  | none => simp [ne_complement ctx.header.bits]
  | some bits => simp [eq_comm]

/-! ## The rule -/

/-- The link of `AcceptBlockHeader` (`prev-blk-not-found`): the list has a
head and the header's `prevBlockHash` is its hash. -/
def linkRule : Rule (List BlockHeader × BlockHeader) :=
  Rule.ofDecidable fun input => input.1.head?.map BlockHeader.hash = some input.2.prevBlockHash

/-- The rule for accepting a header on top of a tip-first list of previous
headers: it extends the head of the list, its proof of work holds, the
contextual chain rule holds with the bits `getNextWorkRequired` requires, and
the BIP94 timewarp check holds. -/
def headerRule (P : HeaderChainParams) : Rule (List BlockHeader × BlockHeader) :=
  Rule.all
    [linkRule,
      Rule.contramap Prod.snd P.pow.proofOfWorkRule,
      Rule.contramap (fun input => HeaderContext.onTop input.1 input.2)
        (HeaderContext.chainRule P.requiredBits P.version),
      Rule.contramap (fun input => HeaderContext.onTop input.1 input.2)
        (HeaderContext.timewarpRule P.pow)]

/-- The link rule holds exactly when the list is a head `parent` on top of
some rest and the header extends `parent`. -/
theorem linkRule_holds_iff (previous : List BlockHeader) (header : BlockHeader) :
    linkRule.Holds (previous, header) ↔
      ∃ parent rest, previous = parent :: rest ∧ header.Extends parent := by
  cases previous with
  | nil => simp [linkRule, Rule.ofDecidable]
  | cons parent rest =>
    simp [linkRule, Rule.ofDecidable, BlockHeader.Extends, eq_comm]

/-- The header rule holds exactly when the header extends the head of the
list, its proof of work holds, `getNextWorkRequired` of the list at the
head's height `previous.length - 1` returns the header's bits, its time is
greater than the list's median time past, the version rule holds at height
`previous.length`, and, under BIP94, when that height is a multiple of the
interval the head of the list is timestamped at most `maxTimewarp` seconds
after the header. -/
theorem headerRule_holds_iff (P : HeaderChainParams) (previous : List BlockHeader)
    (header : BlockHeader) :
    P.headerRule.Holds (previous, header) ↔
      (∃ parent rest, previous = parent :: rest ∧ header.Extends parent) ∧
        P.pow.proofOfWorkRule.Holds header ∧
        P.pow.getNextWorkRequired (previous.length - 1) previous header.time = some header.bits ∧
        medianTimePast previous < header.time.toNat ∧
        P.version.versionRule.Holds (HeaderContext.onTop previous header) ∧
        (P.pow.enforceBip94 = true → previous.length % P.pow.interval = 0 →
          ∀ parent ∈ previous.head?, parent.time.toNat ≤ header.time.toNat + maxTimewarp) := by
  have hbits := P.bitsRule_requiredBits_holds_iff (HeaderContext.onTop previous header)
  simp only [HeaderContext.bitsRule, Rule.ofDecidable] at hbits
  rw [← linkRule_holds_iff]
  simp only [headerRule, Rule.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  change linkRule.Holds _ ∧ P.pow.proofOfWorkRule.Holds header ∧
    (HeaderContext.chainRule P.requiredBits P.version).Holds
      (HeaderContext.onTop previous header) ∧
    (HeaderContext.timewarpRule P.pow).Holds (HeaderContext.onTop previous header) ↔ _
  rw [HeaderContext.chainRule_holds_iff, hbits]
  simp only [PowParams.requiredBitsRule, Rule.ofDecidable, HeaderContext.toDifficultyContext,
    HeaderContext.onTop, HeaderContext.timewarpRule, and_assoc]

section Conjuncts

variable {P : HeaderChainParams} {previous : List BlockHeader} {header : BlockHeader}

/-- A header the header rule accepts extends the head of the list. -/
theorem headerRule_link (h : P.headerRule.Holds (previous, header)) :
    ∃ parent rest, previous = parent :: rest ∧ header.Extends parent :=
  ((P.headerRule_holds_iff _ _).mp h).1

/-- A header the header rule accepts satisfies the proof-of-work rule. -/
theorem headerRule_proofOfWork (h : P.headerRule.Holds (previous, header)) :
    P.pow.proofOfWorkRule.Holds header :=
  ((P.headerRule_holds_iff _ _).mp h).2.1

/-- A header the header rule accepts carries the bits `getNextWorkRequired`
returns for the list at the head's height. -/
theorem headerRule_requiredBits (h : P.headerRule.Holds (previous, header)) :
    P.pow.getNextWorkRequired (previous.length - 1) previous header.time = some header.bits :=
  ((P.headerRule_holds_iff _ _).mp h).2.2.1

/-- A header the header rule accepts has a time greater than the list's
median time past. -/
theorem headerRule_medianTimePast (h : P.headerRule.Holds (previous, header)) :
    medianTimePast previous < header.time.toNat :=
  ((P.headerRule_holds_iff _ _).mp h).2.2.2.1

/-- A header the header rule accepts satisfies the version rule at height
`previous.length`. -/
theorem headerRule_version (h : P.headerRule.Holds (previous, header)) :
    P.version.versionRule.Holds (HeaderContext.onTop previous header) :=
  ((P.headerRule_holds_iff _ _).mp h).2.2.2.2.1

/-- A header the header rule accepts satisfies the BIP94 timewarp check at
height `previous.length`. -/
theorem headerRule_timewarp (h : P.headerRule.Holds (previous, header)) :
    (HeaderContext.timewarpRule P.pow).Holds (HeaderContext.onTop previous header) := by
  have := ((P.headerRule_holds_iff _ _).mp h).2.2.2.2.2
  simpa [HeaderContext.timewarpRule, Rule.ofDecidable, HeaderContext.onTop] using this

end Conjuncts

/-- Without `enforce_BIP94`, the header rule holds exactly when the header
extends the head of the list, its proof of work holds, `getNextWorkRequired`
returns its bits, its time is greater than the median time past, and the
version rule holds: the timewarp conjunct is trivially true. -/
theorem headerRule_holds_iff_of_not_bip94 {P : HeaderChainParams}
    (hbip94 : P.pow.enforceBip94 = false) (previous : List BlockHeader) (header : BlockHeader) :
    P.headerRule.Holds (previous, header) ↔
      (∃ parent rest, previous = parent :: rest ∧ header.Extends parent) ∧
        P.pow.proofOfWorkRule.Holds header ∧
        P.pow.getNextWorkRequired (previous.length - 1) previous header.time = some header.bits ∧
        medianTimePast previous < header.time.toNat ∧
        P.version.versionRule.Holds (HeaderContext.onTop previous header) := by
  rw [headerRule_holds_iff]
  simp [hbip94]

end HeaderChainParams

end BtcLean.Consensus
