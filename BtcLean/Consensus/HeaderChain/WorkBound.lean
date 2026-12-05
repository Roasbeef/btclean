import BtcLean.Consensus.HeaderChain.ForkChoice
/-!
  # A bound on the work of a mainnet header chain

  Core accumulates `nChainWork` in a 256-bit number, so its comparison of
  two chains agrees with the comparison of their unbounded work only while
  both stay below `2 ^ 256` (`coreChainWork_eq_chainWork_of_lt`). This
  module proves that bound for every valid mainnet header chain of at most
  209,664 headers (heights 0 to 209,663), with no other hypothesis.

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

  The bound is real but far below today's chain: mainnet passed height
  209,664 in 2012. The rules allow little more. A valid chain may compress
  each period's timestamps to a quarter of its timespan, since the median
  time past only has to rise by a second per block and the local-clock rule
  is not a validity rule, so in principle a valid chain reaches `2 ^ 256`
  work after about 107 periods, some 216,000 headers. Real chains are far
  from that: mainnet's work is below `2 ^ 100`. For longer chains the
  hypothesis `chainWork headers < 2 ^ 256` stays, as a statement about the
  size of real chains rather than a consensus rule.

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
    with Core's wrapped work is preference with the unbounded work.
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
