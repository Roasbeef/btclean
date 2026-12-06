import BtcLean.Consensus.HeaderChain.Rule
import BtcLean.Consensus.Pow.Work
import Mathlib.Algebra.Order.BigOperators.Group.List
/-!
  # Valid header chains

  `ValidHeaderChain P headers` holds for a tip-first header list that ends in
  the genesis header `P.genesis` and in which every other header satisfies
  `P.headerRule` against the headers below it. This is Core's notion of a
  header chain whose every header passed `AcceptBlockHeader`: `bad-prevblk`
  (`src/validation.cpp:4312, 4353`) rejects a header whose parent is
  invalid, and here the parent's validity is the validity of the rest of the
  list. The genesis header is not checked against any rule, as Core loads it
  from the chain parameters. `checkHeaderChain` decides the predicate.

  Header validity is not block validity: a valid header chain says nothing
  about the transactions of its blocks, and the local-clock rule
  `time-too-new` is not part of it.

  ## What a valid chain gives

  The proof-of-work facts cover every header once the genesis header itself
  satisfies the proof-of-work rule, which is a hypothesis here and is proved
  for mainnet (`HeaderChainParams.mainnet_genesis_proofOfWork`). The
  linkage gives `IsChain` anchored at the genesis header's previous-block
  hash, so the existing tip-commitment theorem `Chain.tip_commits` applies:
  two valid chains of equal length with the same tip hash carry the same
  headers, or two header encodings collide under double SHA-256. The
  timestamp rule gives `TimestampsAfterMedian`, so the median time past never
  decreases along the chain. The required-bits rule gives the retarget
  facts.

  ## Chain work and Core's 256-bit accumulation

  Core accumulates `nChainWork` in a 256-bit number, so it equals
  `chainWork` only while the sum stays below `2 ^ 256` (`coreChainWork_eq`).
  No unconditional bound holds for a valid chain: every header of a valid
  chain has work at least `workOfTarget powLimit` (`2 ^ 32` on mainnet), so a
  valid chain of `2 ^ 224` headers would reach `2 ^ 256`
  (`ValidHeaderChain.length_mul_le_chainWork`). What is proved is the
  conditional statement: when `chainWork headers < 2 ^ 256`, Core's wrapped
  value is the unbounded sum (`coreChainWork_eq_chainWork_of_lt`). The bound
  is a hypothesis about the size of real chains, not a consensus rule.
  `HeaderChain/WorkBound.lean` discharges it for valid mainnet chains of at
  most 216,063 headers (`ValidHeaderChain.mainnet_chainWork_lt_of_length_le`),
  and `Networks/WorkBound.lean` for the test networks.

  Checked claims:

  * `HeaderChainParams.checkHeaderChain_iff`: the checking function accepts
    exactly the valid header chains.
  * `ValidHeaderChain.getLast?_eq`: a valid chain ends in the genesis header.
  * `ValidHeaderChain.headerRule_of_append`: every header of a valid chain
    above genesis satisfies the header rule against the headers below it.
  * `ValidHeaderChain.proofOfWork`, `ValidHeaderChain.target_le_powLimit`:
    if the genesis header satisfies the proof-of-work rule, every header of
    a valid chain does, and its target passes the range check and is at most
    `powLimit`.
  * `ValidHeaderChain.isChain`: a valid chain is hash-linked down to the
    genesis header's previous-block hash.
  * `ValidHeaderChain.tip_commits`: two valid chains of equal length whose
    tips have the same hash carry the same headers, or two header encodings
    at the same depth collide.
  * `ValidHeaderChain.medianTimePast_le`: the median time past of an earlier
    tip of a valid chain is at most that of the whole chain.
  * `ValidHeaderChain.bits_eq_of_not_boundary`,
    `ValidHeaderChain.bits_eq_of_boundary`: without minimum difficulty
    blocks, a header off a period boundary keeps its parent's bits, and a
    header at a boundary carries `calculateNextWorkRequired` of its parent
    and the header `interval - 1` below the parent.
  * `ValidHeaderChain.mainnet_target_bounds`: on mainnet each header's
    target is at most four times its parent's and at least a quarter of it,
    less the compact rounding.
  * `ValidHeaderChain.parent_target_le_powLimit`: if the genesis header
    satisfies the proof-of-work rule, the parent of each header above
    genesis has a target at most the limit.
  * `ValidHeaderChain.bits_eq_of_getElem?_of_not_boundary`: without minimum
    difficulty blocks, headers off a period boundary keep the bits of the
    header above them, so the first header of a period carries the bits of
    its last header. This discharges the BIP94 side condition of the
    per-step theorem.
  * `ValidHeaderChain.permittedDifficultyTransition`: for any parameters
    satisfying `PowParams.RetargetArithmeticBounded` whose genesis header
    satisfies the proof-of-work rule, each header's bits are a permitted
    transition from its parent's.
  * `ValidHeaderChain.mainnet_permittedDifficultyTransition`: on mainnet each
    header's bits are a permitted transition from its parent's; the mainnet
    instance of the general theorem.
  * `chainWork_lt_cons_of_proofOfWork`, `ValidHeaderChain.chainWork_lt_cons`:
    a header with valid proof of work adds positive work, so a valid
    extension has strictly more work.
  * `ValidHeaderChain.length_mul_le_chainWork`,
    `HeaderChainParams.mainnet_workOfTarget_powLimit`: a valid chain's work
    is at least its length times `workOfTarget powLimit`, which is `2 ^ 32`
    on mainnet.
  * `coreChainWork_eq_chainWork_of_lt`: below `2 ^ 256`, Core's wrapped
    accumulation equals the chain work.
-/

namespace BtcLean.Consensus

open BtcLean.Serialize BtcLean.Consensus.Pow

/-- A tip-first header list that ends in the genesis header, in which every
other header satisfies the header rule against the headers below it. -/
def ValidHeaderChain (P : HeaderChainParams) : List BlockHeader → Prop
  | [] => False
  | [header] => header = P.genesis
  | header :: parent :: rest =>
    P.headerRule.Holds (parent :: rest, header) ∧ ValidHeaderChain P (parent :: rest)

namespace HeaderChainParams

/-- Decide whether a tip-first header list is a valid header chain. -/
def checkHeaderChain (P : HeaderChainParams) : List BlockHeader → Bool
  | [] => false
  | [header] => decide (header = P.genesis)
  | header :: parent :: rest =>
    P.headerRule.check (parent :: rest, header) && checkHeaderChain P (parent :: rest)

/-- The checking function accepts exactly the valid header chains. -/
theorem checkHeaderChain_iff (P : HeaderChainParams) :
    (headers : List BlockHeader) → checkHeaderChain P headers = true ↔ ValidHeaderChain P headers
  | [] => by simp [checkHeaderChain, ValidHeaderChain]
  | [_] => by simp [checkHeaderChain, ValidHeaderChain]
  | header :: parent :: rest => by
    rw [checkHeaderChain, ValidHeaderChain, Bool.and_eq_true, P.headerRule.check_iff,
      checkHeaderChain_iff P (parent :: rest)]

/-- Validity of a header chain as a checked rule over tip-first header
lists. -/
def validHeaderChainRule (P : HeaderChainParams) : Rule (List BlockHeader) where
  Holds := ValidHeaderChain P
  check := checkHeaderChain P
  check_iff := checkHeaderChain_iff P

/-- On mainnet the work of a header at the limit is `2 ^ 32`. -/
theorem mainnet_workOfTarget_powLimit : workOfTarget mainnet.pow.powLimit = 2 ^ 32 := by
  change 2 ^ 256 / (2 ^ 224 - 1 + 1) = 2 ^ 32
  norm_num

end HeaderChainParams

/-- Whether a header list is a valid header chain is decidable. -/
instance instDecidablePredValidHeaderChain (P : HeaderChainParams) :
    DecidablePred (ValidHeaderChain P) :=
  fun headers => decidable_of_iff _ (P.checkHeaderChain_iff headers)

/-! ## Work -/

/-- A header that satisfies the proof-of-work rule adds positive work: the
work of a list with it on top exceeds the work of the list. -/
theorem chainWork_lt_cons_of_proofOfWork {p : PowParams} {header : BlockHeader}
    (h : p.proofOfWorkRule.Holds header) (headers : List BlockHeader) :
    chainWork headers < chainWork (header :: headers) := by
  obtain ⟨t, ht, -⟩ := h
  obtain ⟨rfl, hn, ho, hz, -⟩ := (p.deriveTarget_eq_some_iff header.bits t).mp ht
  have := blockProof_pos hn ho (by omega)
  simp only [chainWork, List.map_cons, List.sum_cons]
  omega

/-- Below `2 ^ 256`, Core's wrapped accumulation `nChainWork` equals the
chain work. -/
theorem coreChainWork_eq_chainWork_of_lt {headers : List BlockHeader}
    (h : chainWork headers < 2 ^ 256) : coreChainWork headers = chainWork headers := by
  rw [coreChainWork_eq, Nat.mod_eq_of_lt h]

namespace ValidHeaderChain

variable {P : HeaderChainParams}

/-! ## Shape -/

/-- A valid chain is not empty. -/
theorem ne_nil {headers : List BlockHeader} (hv : ValidHeaderChain P headers) : headers ≠ [] := by
  rintro rfl
  exact hv

/-- The rest of a valid chain below a header that is not genesis is a valid
chain. -/
theorem tail {header parent : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain P (header :: parent :: rest)) : ValidHeaderChain P (parent :: rest) :=
  hv.2

/-- A nonempty lower part of a valid chain is a valid chain. -/
theorem of_append : (newer : List BlockHeader) → {older : List BlockHeader} →
    ValidHeaderChain P (newer ++ older) → older ≠ [] → ValidHeaderChain P older
  | [], _, hv, _ => hv
  | [_], older, hv, hne => by
    obtain ⟨parent, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact hv.2
  | _ :: next :: newer, older, hv, hne => of_append (next :: newer) hv.2 hne

/-- A valid chain ends in the genesis header. -/
theorem getLast?_eq : {headers : List BlockHeader} → ValidHeaderChain P headers →
    headers.getLast? = some P.genesis
  | [_], hv => by simp [show _ = P.genesis from hv]
  | _ :: parent :: rest, hv => by
    rw [List.getLast?_cons_cons]
    exact getLast?_eq hv.2

/-- Every header of a valid chain above genesis satisfies the header rule
against the nonempty list of headers below it. -/
theorem headerRule_of_append (newer : List BlockHeader) {header : BlockHeader}
    {older : List BlockHeader} (hv : ValidHeaderChain P (newer ++ header :: older))
    (hne : older ≠ []) : P.headerRule.Holds (older, header) := by
  obtain ⟨parent, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact (of_append newer hv (List.cons_ne_nil _ _)).1

/-! ## Proof of work -/

/-- If the genesis header satisfies the proof-of-work rule, every header of a
valid chain does. -/
theorem proofOfWork (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis) :
    {headers : List BlockHeader} → ValidHeaderChain P headers →
      ∀ header ∈ headers, P.pow.proofOfWorkRule.Holds header
  | [_], hv => by
    intro header hmem
    rw [List.mem_singleton.mp hmem, show _ = P.genesis from hv]
    exact hgenesis
  | top :: parent :: rest, hv => by
    intro header hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact HeaderChainParams.headerRule_proofOfWork hv.1
    · exact proofOfWork hgenesis hv.2 header hmem

/-- If the genesis header satisfies the proof-of-work rule, every header of a
valid chain has bits whose range check passes with a target at most
`powLimit`, and a hash at most that target. -/
theorem target_le_powLimit (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis)
    {headers : List BlockHeader} (hv : ValidHeaderChain P headers) :
    ∀ header ∈ headers, ∃ t, P.pow.deriveTarget header.bits = some t ∧
      hashToNat header.hash ≤ t ∧ t ≤ P.pow.powLimit := by
  intro header hmem
  obtain ⟨t, ht, hle⟩ := proofOfWork hgenesis hv header hmem
  exact ⟨t, ht, hle, ((P.pow.deriveTarget_eq_some_iff _ t).mp ht).2.2.2.2⟩

/-! ## Linkage -/

/-- A valid chain is hash-linked down to the genesis header's previous-block
hash. -/
theorem isChain : {headers : List BlockHeader} → ValidHeaderChain P headers →
    IsChain P.genesis.prevBlockHash headers
  | [_], hv => by
    rw [show _ = P.genesis from hv]
    exact ⟨rfl, trivial⟩
  | top :: parent :: rest, hv => by
    obtain ⟨parent', rest', heq, hext⟩ := HeaderChainParams.headerRule_link hv.1
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    exact ⟨hext, isChain hv.2⟩

/-- A hash-linked list is the header list of a chain segment. -/
theorem _root_.BtcLean.IsChain.exists_chain {anchor : Hash256} :
    {headers : List BlockHeader} → IsChain anchor headers →
      ∃ tip, ∃ c : Chain anchor tip, c.toList = headers
  | [], _ => ⟨anchor, .nil, rfl⟩
  | top :: rest, ⟨hlink, hrest⟩ => by
    obtain ⟨tip, c, rfl⟩ := IsChain.exists_chain hrest
    have htip : tip = top.prevBlockHash := by rw [hlink, c.tipHash_toList]
    subst htip
    exact ⟨_, .extend top c, rfl⟩

private theorem tipHash_eq_of_head {anchor : Hash256} {l₁ l₂ : List BlockHeader}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (h : l₁.head?.map BlockHeader.hash = l₂.head?.map BlockHeader.hash) :
    tipHash anchor l₁ = tipHash anchor l₂ := by
  cases l₁ <;> cases l₂ <;> simp_all [tipHash]

/-- Two valid chains of equal length whose tips have the same hash carry the
same headers, or the encodings of two different headers at the same depth
from the tip collide under double SHA-256. -/
theorem tip_commits {headers₁ headers₂ : List BlockHeader}
    (hv₁ : ValidHeaderChain P headers₁) (hv₂ : ValidHeaderChain P headers₂)
    (htip : headers₁.head?.map BlockHeader.hash = headers₂.head?.map BlockHeader.hash)
    (hlen : headers₁.length = headers₂.length) :
    headers₁ = headers₂ ∨
      CollisionAt Sha256.sha256d
        (fun i : Fin headers₁.length => Codec.encode headers₁[i])
        (fun i => Codec.encode headers₂[i.cast hlen]) := by
  have ht := tipHash_eq_of_head (anchor := P.genesis.prevBlockHash) hv₁.ne_nil hv₂.ne_nil htip
  obtain ⟨t₁, c₁, rfl⟩ := hv₁.isChain.exists_chain
  obtain ⟨t₂, c₂, rfl⟩ := hv₂.isChain.exists_chain
  rw [c₁.tipHash_toList, c₂.tipHash_toList] at ht
  exact Chain.tip_commits c₁ c₂ ht hlen

/-! ## Median time past -/

/-- Every header of a valid chain above genesis has a time greater than the
median time past of the headers below it. -/
theorem timestampsAfterMedian : {headers : List BlockHeader} → ValidHeaderChain P headers →
    TimestampsAfterMedian headers
  | [_], _ => ⟨fun h => absurd rfl h, trivial⟩
  | _ :: _ :: _, hv =>
    ⟨fun _ => HeaderChainParams.headerRule_medianTimePast hv.1, timestampsAfterMedian hv.2⟩

/-- Along a valid chain the median time past never decreases: the median time
past of an earlier tip `older` is at most that of the whole chain. -/
theorem medianTimePast_le {newer older : List BlockHeader}
    (hv : ValidHeaderChain P (newer ++ older)) :
    medianTimePast older ≤ medianTimePast (newer ++ older) :=
  medianTimePast_le_of_timestampsAfterMedian newer older hv.timestampsAfterMedian

/-! ## Retarget -/

private theorem requiredBits_of_valid {header parent : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain P (header :: parent :: rest)) :
    P.pow.getNextWorkRequired rest.length (parent :: rest) header.time = some header.bits := by
  have := HeaderChainParams.headerRule_requiredBits hv.1
  simpa using this

/-- Without minimum difficulty blocks, a header of a valid chain whose height
`rest.length + 1` is not a multiple of the interval carries its parent's
bits. -/
theorem bits_eq_of_not_boundary (hmin : P.pow.allowMinDifficultyBlocks = false)
    {header parent : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain P (header :: parent :: rest))
    (hboundary : (rest.length + 1) % P.pow.interval ≠ 0) : header.bits = parent.bits := by
  have := requiredBits_of_valid hv
  rw [P.pow.getNextWorkRequired_of_not_boundary hmin hboundary] at this
  exact (Option.some.inj this).symm

/-- A header of a valid chain whose height `rest.length + 1` is a multiple of
the interval carries `calculateNextWorkRequired` of its parent and of the
header `interval - 1` below the parent, which exists. -/
theorem bits_eq_of_boundary {header parent : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain P (header :: parent :: rest))
    (hboundary : (rest.length + 1) % P.pow.interval = 0) :
    ∃ first, (parent :: rest)[P.pow.interval - 1]? = some first ∧
      header.bits = P.pow.calculateNextWorkRequired parent first := by
  have := requiredBits_of_valid hv
  rw [P.pow.getNextWorkRequired_of_boundary hboundary, Option.map_eq_some_iff] at this
  obtain ⟨first, hfirst, heq⟩ := this
  exact ⟨first, hfirst, heq.symm⟩

/-- If the genesis header satisfies the proof-of-work rule, the parent of a
header of a valid chain above genesis has a target at most the limit. -/
theorem parent_target_le_powLimit (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis)
    {header parent : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain P (header :: parent :: rest)) :
    setCompact parent.bits ≤ P.pow.powLimit := by
  obtain ⟨t, ht, -, hle⟩ := target_le_powLimit hgenesis hv parent (by simp)
  rw [((P.pow.deriveTarget_eq_some_iff _ t).mp ht).1] at hle
  exact hle

private theorem mainnet_parent_le_powLimit {header parent : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet (header :: parent :: rest)) :
    setCompact parent.bits ≤ PowParams.mainnet.powLimit :=
  parent_target_le_powLimit HeaderChainParams.mainnet_genesis_proofOfWork hv

/-- On mainnet, each header of a valid chain above genesis has a target at
most four times its parent's, and at least a quarter of its parent's less
the compact rounding: `(old / 4) * 2 ^ 15` is at most the new target times
`2 ^ 15 + 1`. -/
theorem mainnet_target_bounds {header parent : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet (header :: parent :: rest)) :
    setCompact header.bits ≤ setCompact parent.bits * 4 ∧
      setCompact parent.bits / 4 * 2 ^ 15 ≤ setCompact header.bits * (2 ^ 15 + 1) := by
  have hold := mainnet_parent_le_powLimit hv
  by_cases hb : (rest.length + 1) % HeaderChainParams.mainnet.pow.interval = 0
  · obtain ⟨first, -, heq⟩ := bits_eq_of_boundary hv hb
    rw [heq]
    exact ⟨PowParams.mainnet_calculateNextWorkRequired_le_mul_four hold,
      PowParams.mainnet_calculateNextWorkRequired_lower hold⟩
  · rw [bits_eq_of_not_boundary rfl hv hb]
    constructor <;> omega

/-- If `a + 1` is a multiple of `n`, `i + 1 < n` and `i ≤ a`, then `a - i` is
not a multiple of `n`. -/
private theorem sub_mod_ne_zero {a i n : Nat} (ha : (a + 1) % n = 0) (hi : i + 1 < n)
    (hia : i ≤ a) : (a - i) % n ≠ 0 := by
  intro h
  have hd := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero h)
  rw [show a + 1 - (a - i) = i + 1 by omega] at hd
  have := Nat.le_of_dvd (Nat.succ_pos i) hd
  omega

/-- Without minimum difficulty blocks, in a valid chain `header :: rest`, if
the first `j` headers all sit off a period boundary (the header at index `i`
has height `rest.length - i`), then the header at index `j` carries the bits
of the top header. -/
theorem bits_eq_of_getElem?_of_not_boundary (hmin : P.pow.allowMinDifficultyBlocks = false) :
    (j : Nat) → {header : BlockHeader} → {rest : List BlockHeader} →
      ValidHeaderChain P (header :: rest) →
      (∀ i < j, (rest.length - i) % P.pow.interval ≠ 0) →
      {y : BlockHeader} → (header :: rest)[j]? = some y → y.bits = header.bits
  | 0, _, _, _, _, _, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
    rw [hy]
  | _ + 1, _, [], _, _, _, hy => by simp at hy
  | j + 1, _, parent :: rest, hv, hb, _, hy => by
    have h0 := hb 0 (by omega)
    simp only [List.length_cons, Nat.sub_zero] at h0
    have hbits := bits_eq_of_not_boundary hmin hv h0
    have ih := bits_eq_of_getElem?_of_not_boundary hmin j hv.2
      (fun i hi => by
        have := hb (i + 1) (by omega)
        simpa only [List.length_cons, Nat.add_sub_add_right] using this)
      (by simpa only [List.getElem?_cons_succ] using hy)
    rw [ih, hbits]

/-- For parameters satisfying `RetargetArithmeticBounded` whose genesis
header satisfies the proof-of-work rule, each header of a valid chain above
genesis carries bits that `permittedDifficultyTransition` accepts after its
parent's bits at its height `rest.length + 1`. -/
theorem permittedDifficultyTransition (hp : P.pow.RetargetArithmeticBounded)
    (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis) {header parent : BlockHeader}
    {rest : List BlockHeader} (hv : ValidHeaderChain P (header :: parent :: rest)) :
    P.pow.permittedDifficultyTransition (rest.length + 1) parent.bits header.bits = true := by
  cases hmin : P.pow.allowMinDifficultyBlocks
  · by_cases hb : (rest.length + 1) % P.pow.interval = 0
    · obtain ⟨first, hfirst, heq⟩ := bits_eq_of_boundary hv hb
      rw [heq]
      refine hp.permittedDifficultyTransition_calculateNextWorkRequired hb
        (parent_target_le_powLimit hgenesis hv) fun _ _ => ?_
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hfirst
      simp only [List.length_cons] at hlt
      exact bits_eq_of_getElem?_of_not_boundary hmin (P.pow.interval - 1) hv.2
        (fun i hi => sub_mod_ne_zero hb (by omega) (by omega)) hfirst
    · rw [bits_eq_of_not_boundary hmin hv hb]
      simp [PowParams.permittedDifficultyTransition, hb, hmin]
  · simp [PowParams.permittedDifficultyTransition, hmin]

/-- On mainnet, each header of a valid chain above genesis carries bits that
`permittedDifficultyTransition` accepts after its parent's bits at its height
`rest.length + 1`. -/
theorem mainnet_permittedDifficultyTransition {header parent : BlockHeader}
    {rest : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet (header :: parent :: rest)) :
    PowParams.mainnet.permittedDifficultyTransition (rest.length + 1) parent.bits header.bits =
      true :=
  permittedDifficultyTransition PowParams.mainnet_retargetArithmeticBounded
    HeaderChainParams.mainnet_genesis_proofOfWork hv

/-! ## Work along a valid chain -/

/-- Putting a header on a valid chain to form a valid chain strictly
increases the work. -/
theorem chainWork_lt_cons {header parent : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain P (header :: parent :: rest)) :
    chainWork (parent :: rest) < chainWork (header :: parent :: rest) :=
  chainWork_lt_cons_of_proofOfWork (HeaderChainParams.headerRule_proofOfWork hv.1) _

/-- If the genesis header satisfies the proof-of-work rule, the work of a
valid chain is at least its length times the work of a header at the
limit. -/
theorem length_mul_le_chainWork (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis)
    {headers : List BlockHeader} (hv : ValidHeaderChain P headers) :
    headers.length * workOfTarget P.pow.powLimit ≤ chainWork headers := by
  have hle : ∀ x ∈ headers.map (fun header => blockProof header.bits),
      workOfTarget P.pow.powLimit ≤ x := by
    intro x hx
    obtain ⟨header, hmem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, ht, -, htle⟩ := target_le_powLimit hgenesis hv header hmem
    rw [blockProof_of_deriveTarget ht]
    exact workOfTarget_antitone htle
  have := List.length_nsmul_le_sum _ _ hle
  simpa [chainWork] using this

end ValidHeaderChain

end BtcLean.Consensus
