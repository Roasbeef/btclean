import BtcLean.Consensus.HeaderChain.ForkChoice
/-!
  # A bound on the work of a mainnet header chain

  Core accumulates `nChainWork` in a 256-bit number, so its comparison of
  two chains agrees with the comparison of their unbounded work only while
  both stay below `2 ^ 256` (`coreChainWork_eq_chainWork_of_lt`). This
  module proves that bound for every valid mainnet header chain of at most
  216,063 headers (heights 0 to 216,062), with no other hypothesis. The
  upper bound it proves is at least `2 ^ 256` at 216,064 headers, so this
  argument reaches no further; that the rules admit a valid chain whose
  work reaches `2 ^ 256` at that length is argued below in prose and is not
  proved. The fork-choice corollaries below use the 216,063-header bound.
  An earlier, looser argument reaches 209,664 headers; its theorems and
  their corollaries are kept, and nothing in the tree uses them any longer.
  `HeaderChain/MaxChainWork.lean` states the same argument for any
  retargeting parameters.

  ## The per-header bound is useless alone

  A header that passes the proof-of-work range check has a target of at
  least 1, so its work is at most `2 ^ 256 / 2 = 2 ^ 255`
  (`Pow.blockProof_le_of_deriveTarget`). The encoding `0x01010000` decodes to
  target 1 and passes the range check under any positive limit, and its work
  is exactly `2 ^ 255` (`Pow.blockProof_0x01010000`). Validity of a single
  header therefore bounds only chains of two headers.

  ## The bound from the retarget rule

  What limits the work is how fast the target can fall. On mainnet a header
  off a period boundary keeps its parent's bits, and a header at a boundary
  has a target `t'` with `(old / 4) * 2 ^ 15 ≤ t' * (2 ^ 15 + 1)`
  (`ValidHeaderChain.mainnet_target_bounds`). From that,
  `(old + 1) * 2 ^ 15 ≤ 131076 * (t' + 1)`, where `131076 = 4 * (2 ^ 15 + 1)`:
  each retarget divides the target plus one by at most `131076 / 2 ^ 15`,
  a little over 4. A header at height `h` has passed `h / 2016` retargets,
  so `(G + 1) * 2 ^ (15 * k) ≤ 131076 ^ k * (t + 1)` with `k = h / 2016` and
  `G` the genesis target `0xffff * 2 ^ 208`
  (`ValidHeaderChain.mainnet_target_add_one_lower`). The work `2 ^ 256 / (t + 1)`
  of every header of a chain of at most 209,664 headers, which has at most
  103 retargets below its tip, is then at most
  `2 ^ 256 * 131076 ^ 103 / ((G + 1) * 2 ^ 1545)`, and 209,664 times that is
  below `2 ^ 256`. At 104 retargets the same argument gives no bound below
  `2 ^ 256`, so 209,664 headers is as far as it reaches.

  ## The exact threshold

  The factor `131076 / 2 ^ 15` is loose. Iterating the rule itself is
  exact: `HeaderChainParams.mainnetMinimalTarget k` starts from the genesis
  target and applies the retarget over the smallest clamped timespan,
  rounded through the compact encoding, `k` times. Because the retarget is
  monotone in both the previous target and the timespan, and the compact
  rounding is monotone, a header with `k` retargets below it has a target
  at least `mainnetMinimalTarget k`
  (`ValidHeaderChain.mainnet_minimalTarget_le`). Summing the work of those
  targets over the heights gives `HeaderChainParams.mainnetMaxChainWork n`,
  an upper bound on the work of any valid mainnet chain of `n` headers
  (`ValidHeaderChain.mainnet_chainWork_le_maxChainWork`). The kernel
  evaluates it: below `2 ^ 256` at 216,063 headers and at least `2 ^ 256`
  at 216,064. After 107 retargets the smallest target is 1023 (bits
  `0x0203ff00`).

  ## Why the argument cannot reach further

  This section argues, without a full proof, that the bound at 216,063
  headers is the best the consensus rules give, and that no hypothesis
  about header times improves it materially. What is proved is the
  retarget step and the numeric crossing; the time schedule and the
  resulting chain are argued in prose. Every step of
  `mainnetMaxChainWork` is attained by the retarget rule: a period whose
  last header is at most 302,400 seconds after its first is clamped to the
  smallest timespan, and the next bits decode to exactly the next smallest
  target
  (`HeaderChainParams.mainnet_setCompact_calculateNextWorkRequired_of_compressed`).
  The time rule allows that in every period. A header's time need only
  exceed the median of the previous 11 header times, and the local-clock
  rule `time-too-new` is not a validity rule, so header times can rise by
  one second every six headers. Starting at the genesis time and giving
  each header the median time past plus one, every one of the first 107
  periods spans 336 to 338 seconds, and header 216,063 is 36,013 seconds
  after genesis. The 32-bit time field does bound the length of a valid
  chain, since the median time past rises at least once every 11 headers
  and stays below `2 ^ 32`, but the bound is about `11 * 2 ^ 32` headers,
  far past the 216,064 headers at which the work can reach `2 ^ 256`. A
  chain of 216,064 headers whose bits follow `mainnetMinimalTarget` and
  whose times follow the median-plus-one schedule satisfies every header
  rule except the hash condition, and its work is at least `2 ^ 256`
  (`HeaderChainParams.pow_le_mainnetMaxChainWork_216064`).

  That chain cannot be written down as a Lean term: its headers would need
  hashes below targets as small as 1023, which is the work itself. So the
  counterexample is documented rather than constructed. What the kernel
  checks is that the retarget rule admits each step of the minimal-target
  schedule and that the work of that schedule reaches `2 ^ 256` at 216,064
  headers; that the time rule admits the schedule is argued above and not
  proved, so no theorem states that a valid chain attains the bound. Real
  chains are
  far from it: mainnet's work is below `2 ^ 100`. For longer chains the
  hypothesis `chainWork headers < 2 ^ 256` stays, as a statement about the
  size of real chains rather than a consequence of the consensus rules.

  Checked claims:

  * `Pow.blockProof_le_of_deriveTarget`, `Pow.blockProof_0x01010000`: a
    header that passes the range check has work at most `2 ^ 255`, and the
    encoding of target 1 has exactly that work.
  * `ValidHeaderChain.mainnet_genesis_target`: the mainnet genesis target is
    `0xffff * 2 ^ 208`.
  * `ValidHeaderChain.mainnet_target_add_one_lower`: in a valid mainnet chain
    the target plus one of a header with `k` retargets below it is at least
    `(G + 1) * 2 ^ (15 * k) / 131076 ^ k`.
  * `ValidHeaderChain.mainnet_chainWork_lt`: a valid mainnet chain of at most
    209,664 headers has work below `2 ^ 256`.
  * `ValidHeaderChain.mainnet_coreChainWork_eq`,
    `ValidHeaderChain.mainnet_coreChainWork_lt_iff`: for such chains Core's
    wrapped `nChainWork` equals the chain work, and comparing Core's wrapped
    values is comparing chain work.
  * `HeaderChainParams.mainnet_preferredHeaderChain_iff_coreChainWork`:
    among candidates of at most 209,664 headers, header-chain preference
    with Core's wrapped work is preference with the unbounded work. This
    and the three theorems above are superseded by the 216,063-header forms
    below and are no longer used in the tree.
  * `HeaderChainParams.mainnetMaxChainWork_succ`,
    `HeaderChainParams.mainnetMaxChainWork_mono`: the bound for `n + 1`
    headers adds the work of the smallest target after `n / 2016`
    retargets, so it grows with the length.
  * `ValidHeaderChain.mainnet_minimalTarget_le`: in a valid mainnet chain a
    header with `k` retargets below it has a target at least
    `mainnetMinimalTarget k`.
  * `ValidHeaderChain.mainnet_blockProof_le_minimalTarget`,
    `ValidHeaderChain.mainnet_chainWork_le_maxChainWork`: each header's work
    is at most the work of that smallest target, and a valid mainnet
    chain's work is at most `mainnetMaxChainWork` of its length.
  * `HeaderChainParams.mainnetMaxChainWork_216063_lt`,
    `HeaderChainParams.pow_le_mainnetMaxChainWork_216064`,
    `HeaderChainParams.mainnetMinimalTarget_107`: the bound is below
    `2 ^ 256` at 216,063 headers and at least `2 ^ 256` at 216,064; the
    smallest target after 107 retargets is 1023.
  * `ValidHeaderChain.mainnet_chainWork_lt_of_length_le`: a valid mainnet
    chain of at most 216,063 headers has work below `2 ^ 256`.
  * `ValidHeaderChain.mainnet_coreChainWork_eq_of_length_le`,
    `ValidHeaderChain.mainnet_coreChainWork_lt_iff_of_length_le`: for such
    chains Core's wrapped `nChainWork` equals the chain work, and comparing
    Core's wrapped values is comparing chain work.
  * `HeaderChainParams.mainnet_preferredHeaderChain_iff_coreChainWork_of_length_le`,
    `HeaderChainParams.mainnet_preferredWithTieBreak_iff_coreChainWork_of_length_le`:
    among candidates of at most 216,063 headers, header-chain preference
    with Core's wrapped work is preference with the unbounded work, with or
    without a tie break.
  * `HeaderChainParams.mainnet_setCompact_calculateNextWorkRequired_of_compressed`:
    the retarget rule admits each step of the minimal-target schedule,
    since a period of at most 302,400 seconds retargets a header at the
    smallest target after `k` retargets to the smallest target after
    `k + 1`.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

namespace Pow

/-- The work of an encoding whose range check passes is at most `2 ^ 255`. -/
theorem blockProof_le_of_deriveTarget {p : PowParams} {nBits : UInt32} {t : Nat}
    (h : p.deriveTarget nBits = some t) : blockProof nBits ≤ 2 ^ 255 := by
  rw [blockProof_of_deriveTarget h, workOfTarget]
  have ht := ((p.deriveTarget_eq_some_iff nBits t).mp h).2.2.2.1
  calc 2 ^ 256 / (t + 1) ≤ 2 ^ 256 / 2 := Nat.div_le_div_left (by omega) (by norm_num)
    _ = 2 ^ 255 := by norm_num

/-- The encoding `0x01010000` decodes to target 1, passes the range check
under any positive limit, and has work exactly `2 ^ 255`. -/
theorem blockProof_0x01010000 (p : PowParams) (hlimit : 0 < p.powLimit) :
    p.deriveTarget 0x01010000 = some 1 ∧ blockProof 0x01010000 = 2 ^ 255 := by
  have hs : setCompact 0x01010000 = 1 := by decide
  have hn : compactNegative 0x01010000 = false := by decide
  have ho : compactOverflow 0x01010000 = false := by decide
  have hd : p.deriveTarget 0x01010000 = some 1 :=
    (p.deriveTarget_eq_some_iff _ _).mpr ⟨hs.symm, hn, ho, Nat.one_pos, hlimit⟩
  refine ⟨hd, ?_⟩
  rw [blockProof_of_deriveTarget hd, workOfTarget]
  norm_num

end Pow

namespace ValidHeaderChain

/-- The mainnet genesis header's target is `0xffff * 2 ^ 208`. -/
theorem mainnet_genesis_target :
    setCompact HeaderChainParams.mainnet.genesis.bits = 0xffff * 2 ^ 208 := by
  change setCompact 0x1d00ffff = _
  decide +kernel

/-- In a valid mainnet chain, a header with `k` retargets below it, `k` being
its height `rest.length` divided by 2016, has target `t` with
`(G + 1) * 2 ^ (15 * k) ≤ 131076 ^ k * (t + 1)`, where `G` is the genesis
target. -/
theorem mainnet_target_add_one_lower :
    {header : BlockHeader} → {rest : List BlockHeader} →
      ValidHeaderChain HeaderChainParams.mainnet (header :: rest) →
      (setCompact HeaderChainParams.mainnet.genesis.bits + 1) * 2 ^ (15 * (rest.length / 2016)) ≤
        131076 ^ (rest.length / 2016) * (setCompact header.bits + 1)
  | header, [], hv => by
    rw [show header = HeaderChainParams.mainnet.genesis from hv]
    simp
  | header, parent :: rest, hv => by
    have ih := mainnet_target_add_one_lower hv.2
    have hint : HeaderChainParams.mainnet.pow.interval = 2016 := rfl
    simp only [List.length_cons] at ih ⊢
    generalize setCompact HeaderChainParams.mainnet.genesis.bits + 1 = g at ih ⊢
    by_cases hb : (rest.length + 1) % HeaderChainParams.mainnet.pow.interval = 0
    · have hk : (rest.length + 1) / 2016 = rest.length / 2016 + 1 := by
        rw [hint] at hb
        omega
      have hstep :
          (setCompact parent.bits + 1) * 2 ^ 15 ≤ 131076 * (setCompact header.bits + 1) := by
        have h := (mainnet_target_bounds hv).2
        generalize setCompact parent.bits = a at h ⊢
        generalize setCompact header.bits = b at h ⊢
        have hq : a ≤ 4 * (a / 4) + 3 := by omega
        generalize a / 4 = q at h hq
        linarith
      rw [hk]
      generalize rest.length / 2016 = k at ih ⊢
      calc g * 2 ^ (15 * (k + 1)) = g * 2 ^ (15 * k) * 2 ^ 15 := by ring
        _ ≤ 131076 ^ k * (setCompact parent.bits + 1) * 2 ^ 15 := Nat.mul_le_mul_right _ ih
        _ = 131076 ^ k * ((setCompact parent.bits + 1) * 2 ^ 15) := by ring
        _ ≤ 131076 ^ k * (131076 * (setCompact header.bits + 1)) := Nat.mul_le_mul_left _ hstep
        _ = 131076 ^ (k + 1) * (setCompact header.bits + 1) := by ring
    · have hk : (rest.length + 1) / 2016 = rest.length / 2016 := by
        rw [hint] at hb
        omega
      rw [hk, bits_eq_of_not_boundary rfl hv hb]
      exact ih

/-- In a valid mainnet chain of at most 209,664 headers, each header's work
times `(G + 1) * 2 ^ (15 * 103)` is at most `2 ^ 256 * 131076 ^ 103`, where `G`
is the genesis target. -/
private theorem mainnet_blockProof_mul_le {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet headers) (hlen : headers.length ≤ 209664)
    {header : BlockHeader} (hmem : header ∈ headers) :
    blockProof header.bits *
        ((setCompact HeaderChainParams.mainnet.genesis.bits + 1) * 2 ^ (15 * 103)) ≤
      2 ^ 256 * 131076 ^ 103 := by
  obtain ⟨newer, older, rfl⟩ := List.append_of_mem hmem
  have hlow := mainnet_target_add_one_lower (of_append newer hv (List.cons_ne_nil _ _))
  obtain ⟨t, ht, -, -⟩ :=
    target_le_powLimit HeaderChainParams.mainnet_genesis_proofOfWork hv header hmem
  rw [blockProof_of_deriveTarget ht, workOfTarget]
  obtain ⟨rfl, -⟩ := (PowParams.mainnet.deriveTarget_eq_some_iff _ t).mp ht
  have hk : older.length / 2016 ≤ 103 := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  generalize older.length / 2016 = k at hk hlow
  generalize setCompact HeaderChainParams.mainnet.genesis.bits + 1 = g at hlow ⊢
  generalize setCompact header.bits + 1 = u at hlow ⊢
  generalize hc : (131076 : Nat) = c at hlow ⊢
  have hpow : (2 : Nat) ^ (15 * (103 - k)) ≤ c ^ (103 - k) := by
    rw [pow_mul, ← hc]
    exact Nat.pow_le_pow_left (by norm_num) _
  have hext : g * 2 ^ (15 * 103) ≤ c ^ 103 * u :=
    calc g * 2 ^ (15 * 103) = g * 2 ^ (15 * k) * 2 ^ (15 * (103 - k)) := by
          rw [mul_assoc, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hk]
      _ ≤ c ^ k * u * c ^ (103 - k) := Nat.mul_le_mul hlow hpow
      _ = c ^ (k + (103 - k)) * u := by ring
      _ = c ^ 103 * u := by rw [Nat.add_sub_cancel' hk]
  generalize (2 : Nat) ^ 256 = n
  calc n / u * (g * 2 ^ (15 * 103)) ≤ n / u * (c ^ 103 * u) := Nat.mul_le_mul_left _ hext
    _ = n / u * u * c ^ 103 := by ring
    _ ≤ n * c ^ 103 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-- If every header of a list has work times `m` at most `b`, the list's work
times `m` is at most its length times `b`. -/
private theorem chainWork_mul_le {m b : Nat} :
    (headers : List BlockHeader) → (∀ header ∈ headers, blockProof header.bits * m ≤ b) →
      chainWork headers * m ≤ headers.length * b
  | [], _ => by simp [chainWork]
  | header :: rest, h => by
    have ih := chainWork_mul_le rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hh := h header List.mem_cons_self
    simp only [chainWork, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Nat.add_mul, Nat.succ_mul]
    omega

/-- A valid mainnet header chain of at most 209,664 headers has work below
`2 ^ 256`. -/
theorem mainnet_chainWork_lt {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet headers) (hlen : headers.length ≤ 209664) :
    chainWork headers < 2 ^ 256 := by
  have hsum := chainWork_mul_le headers fun _ hmem => mainnet_blockProof_mul_le hv hlen hmem
  have hnum : 209664 * (2 ^ 256 * 131076 ^ 103) <
      2 ^ 256 * ((setCompact HeaderChainParams.mainnet.genesis.bits + 1) * 2 ^ (15 * 103)) := by
    rw [mainnet_genesis_target]
    decide +kernel
  exact Nat.lt_of_mul_lt_mul_right
    ((hsum.trans (Nat.mul_le_mul_right _ hlen)).trans_lt hnum)

/-- For a valid mainnet header chain of at most 209,664 headers, Core's
wrapped `nChainWork` equals the chain work. -/
theorem mainnet_coreChainWork_eq {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet headers) (hlen : headers.length ≤ 209664) :
    coreChainWork headers = chainWork headers :=
  coreChainWork_eq_chainWork_of_lt (mainnet_chainWork_lt hv hlen)

/-- For two valid mainnet header chains of at most 209,664 headers each, Core's
wrapped work of the first is less than the second's exactly when its chain
work is less. -/
theorem mainnet_coreChainWork_lt_iff {headers₁ headers₂ : List BlockHeader}
    (hv₁ : ValidHeaderChain HeaderChainParams.mainnet headers₁) (hlen₁ : headers₁.length ≤ 209664)
    (hv₂ : ValidHeaderChain HeaderChainParams.mainnet headers₂) (hlen₂ : headers₂.length ≤ 209664) :
    coreChainWork headers₁ < coreChainWork headers₂ ↔ chainWork headers₁ < chainWork headers₂ := by
  rw [mainnet_coreChainWork_eq hv₁ hlen₁, mainnet_coreChainWork_eq hv₂ hlen₂]

end ValidHeaderChain

/-! ## The exact threshold -/

namespace HeaderChainParams

/-- A lower bound on the target of a header of a valid mainnet chain with `k`
retargets below it: the genesis target `0x1d00ffff` decoded, then for each period the
target `retarget` computes over the smallest clamped timespan, a quarter of
the target timespan, rounded through the compact encoding. -/
def mainnetMinimalTarget : Nat → Nat
  | 0 => setCompact 0x1d00ffff
  | k + 1 => setCompact (getCompact (PowParams.mainnet.retarget (mainnetMinimalTarget k)
      (PowParams.mainnet.targetTimespan / 4)))

/-- An upper bound on the work of a valid mainnet chain of `n` headers: each of
the `n / 2016` full periods contributes 2016 headers at the work of its
smallest target, and the last `n % 2016` headers have the work of the next
smallest target. -/
def mainnetMaxChainWork (n : Nat) : Nat :=
  ((List.range (n / 2016)).map fun k => 2016 * workOfTarget (mainnetMinimalTarget k)).sum +
    n % 2016 * workOfTarget (mainnetMinimalTarget (n / 2016))

/-- The smallest target before any retarget is the mainnet genesis
target. -/
theorem mainnetMinimalTarget_zero : mainnetMinimalTarget 0 = setCompact mainnet.genesis.bits :=
  rfl

/-- The work bound for `n + 1` headers is the bound for `n` headers plus the
work of the smallest target after `n / 2016` retargets. -/
theorem mainnetMaxChainWork_succ (n : Nat) :
    mainnetMaxChainWork (n + 1) =
      mainnetMaxChainWork n + workOfTarget (mainnetMinimalTarget (n / 2016)) := by
  unfold mainnetMaxChainWork
  by_cases h : n % 2016 = 2015
  · have hq : (n + 1) / 2016 = n / 2016 + 1 := by omega
    have hr : (n + 1) % 2016 = 0 := by omega
    rw [hq, hr, h, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · have hq : (n + 1) / 2016 = n / 2016 := by omega
    have hr : (n + 1) % 2016 = n % 2016 + 1 := by omega
    rw [hq, hr]
    ring

/-- The work bound of a mainnet chain does not decrease with its
length. -/
theorem mainnetMaxChainWork_mono : Monotone mainnetMaxChainWork :=
  monotone_nat_of_le_succ fun n => by rw [mainnetMaxChainWork_succ]; omega

/-- The work bound of a valid mainnet chain of 216,063 headers is below
`2 ^ 256`. -/
theorem mainnetMaxChainWork_216063_lt : mainnetMaxChainWork 216063 < 2 ^ 256 := by
  decide +kernel

/-- The work bound of a valid mainnet chain of 216,064 headers is at least
`2 ^ 256`. -/
theorem pow_le_mainnetMaxChainWork_216064 : 2 ^ 256 ≤ mainnetMaxChainWork 216064 := by
  decide +kernel

/-- The smallest target after 107 retargets is 1023, the decoding of
`0x0203ff00`. -/
theorem mainnetMinimalTarget_107 :
    mainnetMinimalTarget 107 = 1023 ∧ getCompact 1023 = 0x0203ff00 := by
  decide +kernel

/-- The smallest targets are attained: on mainnet, if a period's last header
carries a target equal to the smallest target after `k` retargets and its
time is at most a quarter of the target timespan (302,400 seconds) after the
period's first header, the bits `calculateNextWorkRequired` returns decode to
the smallest target after `k + 1` retargets. -/
theorem mainnet_setCompact_calculateNextWorkRequired_of_compressed {last first : BlockHeader}
    {k : Nat} (hlast : setCompact last.bits = mainnetMinimalTarget k)
    (htime : last.time.toNat ≤ first.time.toNat + 302400) :
    setCompact (PowParams.mainnet.calculateNextWorkRequired last first) =
      mainnetMinimalTarget (k + 1) := by
  have hspan : PowParams.mainnet.clampedTimespan last.time first.time =
      PowParams.mainnet.targetTimespan / 4 := by
    have hT : PowParams.mainnet.targetTimespan = 1209600 := rfl
    unfold PowParams.clampedTimespan
    simp only [hT]
    split_ifs <;> omega
  change setCompact (getCompact (PowParams.mainnet.retarget (setCompact last.bits)
    (PowParams.mainnet.clampedTimespan last.time first.time))) = _
  rw [hspan, hlast]
  rfl

end HeaderChainParams

namespace ValidHeaderChain

open HeaderChainParams in
/-- In a valid mainnet chain, a header with `k` retargets below it, `k` being
its height `rest.length` divided by 2016, has a target at least the smallest
target after `k` retargets. -/
theorem mainnet_minimalTarget_le :
    {header : BlockHeader} → {rest : List BlockHeader} →
      ValidHeaderChain HeaderChainParams.mainnet (header :: rest) →
      mainnetMinimalTarget (rest.length / 2016) ≤ setCompact header.bits
  | header, [], hv => by
    rw [show header = HeaderChainParams.mainnet.genesis from hv]
    exact le_of_eq mainnetMinimalTarget_zero
  | header, parent :: rest, hv => by
    have ih := mainnet_minimalTarget_le hv.2
    have hint : HeaderChainParams.mainnet.pow.interval = 2016 := rfl
    simp only [List.length_cons] at ih ⊢
    by_cases hb : (rest.length + 1) % HeaderChainParams.mainnet.pow.interval = 0
    · have hk : (rest.length + 1) / 2016 = rest.length / 2016 + 1 := by
        rw [hint] at hb
        omega
      obtain ⟨first, -, heq⟩ := bits_eq_of_boundary hv hb
      have hold := parent_target_le_powLimit HeaderChainParams.mainnet_genesis_proofOfWork hv
      have hp := PowParams.mainnet_retargetArithmeticBounded
      obtain ⟨hlo, hhi⟩ := PowParams.mainnet.clampedTimespan_mem parent.time first.time
      have hlim : PowParams.mainnet.powLimit < 2 ^ 256 := hp.2.2.1
      rw [hk, heq]
      change setCompact (getCompact (PowParams.mainnet.retarget
          (mainnetMinimalTarget (rest.length / 2016)) (PowParams.mainnet.targetTimespan / 4))) ≤
        setCompact (getCompact (PowParams.mainnet.retarget (setCompact parent.bits)
          (PowParams.mainnet.clampedTimespan parent.time first.time)))
      refine setCompact_getCompact_mono ?_
        (lt_of_le_of_lt (PowParams.mainnet.retarget_le_powLimit _ _) hlim)
      exact (hp.retarget_mono_left ih hold (by decide)).trans (hp.retarget_mono hold hlo hhi)
    · have hk : (rest.length + 1) / 2016 = rest.length / 2016 := by
        rw [hint] at hb
        omega
      rw [hk, bits_eq_of_not_boundary rfl hv hb]
      exact ih

open HeaderChainParams in
/-- In a valid mainnet chain, a header with `k` retargets below it has work at
most the work of the smallest target after `k` retargets. -/
theorem mainnet_blockProof_le_minimalTarget {header : BlockHeader} {rest : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet (header :: rest)) :
    blockProof header.bits ≤ workOfTarget (mainnetMinimalTarget (rest.length / 2016)) := by
  obtain ⟨t, ht, -, -⟩ :=
    target_le_powLimit HeaderChainParams.mainnet_genesis_proofOfWork hv header List.mem_cons_self
  rw [blockProof_of_deriveTarget ht, ((PowParams.mainnet.deriveTarget_eq_some_iff _ t).mp ht).1]
  exact workOfTarget_antitone (mainnet_minimalTarget_le hv)

open HeaderChainParams in
/-- The work of a valid mainnet chain is at most `mainnetMaxChainWork` of its
length. -/
theorem mainnet_chainWork_le_maxChainWork :
    {headers : List BlockHeader} → ValidHeaderChain HeaderChainParams.mainnet headers →
      chainWork headers ≤ mainnetMaxChainWork headers.length
  | [header], hv => by
    have h := mainnet_blockProof_le_minimalTarget hv
    have hs := mainnetMaxChainWork_succ 0
    have h0 : mainnetMaxChainWork 0 = 0 := rfl
    simp only [chainWork, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_div] at h hs ⊢
    omega
  | header :: parent :: rest, hv => by
    have h := mainnet_blockProof_le_minimalTarget hv
    have ih := mainnet_chainWork_le_maxChainWork hv.2
    have hs := mainnetMaxChainWork_succ (parent :: rest).length
    simp only [chainWork, List.map_cons, List.sum_cons, List.length_cons] at h ih hs ⊢
    omega

/-- A valid mainnet header chain of at most 216,063 headers has work below
`2 ^ 256`. The bound that gives this, `mainnetMaxChainWork`, is at least
`2 ^ 256` at 216,064 headers. -/
theorem mainnet_chainWork_lt_of_length_le {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet headers) (hlen : headers.length ≤ 216063) :
    chainWork headers < 2 ^ 256 :=
  (mainnet_chainWork_le_maxChainWork hv).trans_lt
    ((HeaderChainParams.mainnetMaxChainWork_mono hlen).trans_lt
      HeaderChainParams.mainnetMaxChainWork_216063_lt)

/-- For a valid mainnet header chain of at most 216,063 headers, Core's
wrapped `nChainWork` equals the chain work. -/
theorem mainnet_coreChainWork_eq_of_length_le {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.mainnet headers) (hlen : headers.length ≤ 216063) :
    coreChainWork headers = chainWork headers :=
  coreChainWork_eq_chainWork_of_lt (mainnet_chainWork_lt_of_length_le hv hlen)

/-- For two valid mainnet header chains of at most 216,063 headers each,
Core's wrapped work of the first is less than the second's exactly when its
chain work is less. -/
theorem mainnet_coreChainWork_lt_iff_of_length_le {headers₁ headers₂ : List BlockHeader}
    (hv₁ : ValidHeaderChain HeaderChainParams.mainnet headers₁) (hlen₁ : headers₁.length ≤ 216063)
    (hv₂ : ValidHeaderChain HeaderChainParams.mainnet headers₂) (hlen₂ : headers₂.length ≤ 216063) :
    coreChainWork headers₁ < coreChainWork headers₂ ↔ chainWork headers₁ < chainWork headers₂ :=
  coreChainWork_lt_iff (mainnet_chainWork_lt_of_length_le hv₁ hlen₁)
    (mainnet_chainWork_lt_of_length_le hv₂ hlen₂)

end ValidHeaderChain

/-- Among candidates of at most 216,063 headers each, a chain is a preferred
mainnet header chain exactly when it is preferred with Core's wrapped
`nChainWork` as the work. -/
theorem HeaderChainParams.mainnet_preferredHeaderChain_iff_coreChainWork_of_length_le
    {candidates : Set (List BlockHeader)} {chain : List BlockHeader}
    (hlen : ∀ other ∈ candidates, other.length ≤ 216063) :
    HeaderChainParams.mainnet.PreferredHeaderChain candidates chain ↔
      Preferred coreChainWork (ValidHeaderChain HeaderChainParams.mainnet) candidates chain :=
  HeaderChainParams.preferredHeaderChain_iff_coreChainWork fun other hother hv =>
    ValidHeaderChain.mainnet_chainWork_lt_of_length_le hv (hlen other hother)

/-- Among candidates of at most 216,063 headers each, a chain is preferred
among valid mainnet header chains with a tie break exactly when it is
preferred with the same tie break and Core's wrapped `nChainWork` as the
work. -/
theorem HeaderChainParams.mainnet_preferredWithTieBreak_iff_coreChainWork_of_length_le
    {candidates : Set (List BlockHeader)} {chain : List BlockHeader}
    {before : List BlockHeader → List BlockHeader → Prop}
    (hlen : ∀ other ∈ candidates, other.length ≤ 216063) :
    PreferredWithTieBreak chainWork (ValidHeaderChain HeaderChainParams.mainnet) before
        candidates chain ↔
      PreferredWithTieBreak coreChainWork (ValidHeaderChain HeaderChainParams.mainnet) before
        candidates chain :=
  HeaderChainParams.preferredWithTieBreak_iff_coreChainWork fun other hother hv =>
    ValidHeaderChain.mainnet_chainWork_lt_of_length_le hv (hlen other hother)

/-- Among candidates of at most 209,664 headers each, a chain is a preferred
mainnet header chain exactly when it is preferred with Core's wrapped
`nChainWork` as the work. -/
theorem HeaderChainParams.mainnet_preferredHeaderChain_iff_coreChainWork
    {candidates : Set (List BlockHeader)} {chain : List BlockHeader}
    (hlen : ∀ other ∈ candidates, other.length ≤ 209664) :
    HeaderChainParams.mainnet.PreferredHeaderChain candidates chain ↔
      Preferred coreChainWork (ValidHeaderChain HeaderChainParams.mainnet) candidates chain := by
  constructor
  · rintro ⟨hmem, hv, hmax⟩
    refine ⟨hmem, hv, fun other hother hvo => ?_⟩
    rw [ValidHeaderChain.mainnet_coreChainWork_eq hvo (hlen other hother),
      ValidHeaderChain.mainnet_coreChainWork_eq hv (hlen chain hmem)]
    exact hmax other hother hvo
  · rintro ⟨hmem, hv, hmax⟩
    refine ⟨hmem, hv, fun other hother hvo => ?_⟩
    rw [← ValidHeaderChain.mainnet_coreChainWork_eq hvo (hlen other hother),
      ← ValidHeaderChain.mainnet_coreChainWork_eq hv (hlen chain hmem)]
    exact hmax other hother hvo

end BtcLean.Consensus
