import BtcLean.Consensus.HeaderChain.WorkBound
/-!
  # A work bound for any retargeting network

  `HeaderChain/WorkBound.lean` bounds the work of a valid mainnet header
  chain by iterating the retarget rule from the genesis target. This module
  states the same argument for any header chain parameters, so that the
  test networks get their own bounds (`Networks/WorkBound.lean`).

  ## What carries the bound

  A lower bound on each header's work, such as the `workOfTarget powLimit`
  of `ValidHeaderChain.length_mul_le_chainWork`, bounds the total work from
  below, not from above. An upper bound on the total needs an upper bound on
  each header's work, which is a lower bound on each header's target. The
  limit alone gives only a target of at least 1 and a work of at most
  `2 ^ 255` per header. What bounds the target from below is the retarget
  rule: a target can fall by at most a factor of four per period.

  `HeaderChainParams.minimalTarget P k` starts from the genesis target and
  applies the retarget over the smallest clamped timespan, a quarter of the
  target timespan, rounded through the compact encoding, `k` times.
  `ValidHeaderChain.minimalTarget_le` proves that a header with `k`
  retargets below it has a target at least `minimalTarget P k`, under three
  hypotheses: the parameters satisfy `RetargetArithmeticBounded` (no
  wrapping in the retarget arithmetic), the genesis header satisfies the
  proof-of-work rule, and the no-retargeting flag is clear.

  The minimum-difficulty rule of the test networks does not weaken the
  bound. Off a period boundary a header there carries either the limit's
  encoding, whose target is at least every `minimalTarget P k`, or the bits
  the minimum-difficulty walk reaches, which are the bits of an earlier
  header of the same period. At a boundary the retarget starts from the
  last header of the period, or from the first one under BIP94; both are in
  the period, so both have a target at least `minimalTarget P k`. Since the
  retarget is monotone in the starting target and in the timespan, and the
  compact rounding is monotone, the new target is at least
  `minimalTarget P (k + 1)`.

  `HeaderChainParams.maxChainWork P n` sums the work of those smallest
  targets over the heights of a chain of `n` headers. It is an upper bound
  on the work of every valid chain of `n` headers
  (`ValidHeaderChain.chainWork_le_maxChainWork`); whether a valid chain
  attains it is not proved here. On mainnet it is `mainnetMaxChainWork`
  (`HeaderChainParams.mainnet_maxChainWork`).

  Regtest sets the no-retargeting flag, so it is outside this theorem; its
  bound is exact and simpler, and is in `Networks/WorkBound.lean`.

  Checked claims:

  * `HeaderChainParams.minimalTarget_le_setCompact_powLimitCompact`: under
    the hypotheses above, every `minimalTarget P k` is at most the target
    the limit's compact encoding decodes to.
  * `PowParams.minDifficultyWalk_eq_some`: the bits the minimum-difficulty
    walk returns from height `h` are the bits of a header at most
    `h % interval` places below its start, so in the same period.
  * `ValidHeaderChain.minimalTarget_le`: in a valid chain a header with `k`
    retargets below it has a target at least `minimalTarget P k`.
  * `ValidHeaderChain.blockProof_le_minimalTarget`,
    `ValidHeaderChain.chainWork_le_maxChainWork`: each header's work is at
    most the work of that smallest target, and a valid chain's work is at
    most `maxChainWork` of its length.
  * `HeaderChainParams.maxChainWork_succ`, `HeaderChainParams.maxChainWork_mono`:
    the bound for `n + 1` headers adds the work of the smallest target after
    `n / interval` retargets, so it grows with the length.
  * `ValidHeaderChain.chainWork_lt_of_maxChainWork_lt`: if the bound at `n`
    headers is below `2 ^ 256`, so is the work of every valid chain of at
    most `n` headers.
  * `HeaderChainParams.mainnet_minimalTarget`,
    `HeaderChainParams.mainnet_maxChainWork`: on mainnet the general
    definitions are `mainnetMinimalTarget` and `mainnetMaxChainWork`.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

namespace HeaderChainParams

/-- A lower bound on the target of a header of a valid chain under `P` with
`k` retargets below it, when the no-retargeting flag is clear: the genesis target,
then for each period the target `retarget` computes over the smallest
clamped timespan, a quarter of the target timespan, rounded through the
compact encoding. -/
def minimalTarget (P : HeaderChainParams) : Nat → Nat
  | 0 => setCompact P.genesis.bits
  | k + 1 => setCompact (getCompact (P.pow.retarget (P.minimalTarget k) (P.pow.targetTimespan / 4)))

/-- An upper bound on the work of a valid chain of `n` headers under `P`:
each of the `n / interval` full periods contributes `interval` headers at the
work of its smallest target, and the last `n % interval` headers have the
work of the next smallest target. -/
def maxChainWork (P : HeaderChainParams) (n : Nat) : Nat :=
  ((List.range (n / P.pow.interval)).map fun k =>
      P.pow.interval * workOfTarget (P.minimalTarget k)).sum +
    n % P.pow.interval * workOfTarget (P.minimalTarget (n / P.pow.interval))

/-- On mainnet, the smallest target after `k` retargets is
`mainnetMinimalTarget k`. -/
theorem mainnet_minimalTarget : mainnet.minimalTarget = mainnetMinimalTarget := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change setCompact (getCompact (mainnet.pow.retarget (mainnet.minimalTarget k) _)) = _
    rw [ih]
    rfl

/-- On mainnet, the work bound of `n` headers is `mainnetMaxChainWork n`. -/
theorem mainnet_maxChainWork : mainnet.maxChainWork = mainnetMaxChainWork := by
  funext n
  simp only [maxChainWork, mainnetMaxChainWork, mainnet_minimalTarget]
  rfl

/-- The bound for `n + 1` headers is the bound for `n` headers plus the work
of the smallest target after `n / interval` retargets. -/
theorem maxChainWork_succ (P : HeaderChainParams) (n : Nat) :
    P.maxChainWork (n + 1) =
      P.maxChainWork n + workOfTarget (P.minimalTarget (n / P.pow.interval)) := by
  unfold maxChainWork
  generalize P.pow.interval = i
  generalize hw : (fun k => workOfTarget (P.minimalTarget k)) = w
  have hw' : ∀ k, workOfTarget (P.minimalTarget k) = w k := fun k => by rw [← hw]
  simp only [hw']
  have h1 := Nat.div_add_mod n i
  have h2 := Nat.div_add_mod (n + 1) i
  by_cases hd : i ∣ n + 1
  · have hq : (n + 1) / i = n / i + 1 := Nat.succ_div_of_dvd hd
    have hr : (n + 1) % i = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [hq, hr, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hq, hr, Nat.mul_add] at h2
    have hm : n % i + 1 = i := by omega
    have key : i * w (n / i) = n % i * w (n / i) + w (n / i) := by
      have : i * w (n / i) = (n % i + 1) * w (n / i) := by rw [hm]
      rw [this]
      ring
    rw [key]
    ring
  · have hq : (n + 1) / i = n / i := Nat.succ_div_of_not_dvd hd
    rw [hq] at h2 ⊢
    have hr : (n + 1) % i = n % i + 1 := by omega
    rw [hr]
    ring

/-- The work bound does not decrease with the length. -/
theorem maxChainWork_mono (P : HeaderChainParams) : Monotone P.maxChainWork :=
  monotone_nat_of_le_succ fun n => by rw [maxChainWork_succ]; omega

/-- If the parameters satisfy `RetargetArithmeticBounded` and the genesis
header satisfies the proof-of-work rule, every smallest target is at most
the target the limit's compact encoding decodes to. -/
theorem minimalTarget_le_setCompact_powLimitCompact {P : HeaderChainParams}
    (hp : P.pow.RetargetArithmeticBounded) (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis) :
    (k : Nat) → P.minimalTarget k ≤ setCompact P.pow.powLimitCompact
  | 0 => by
    obtain ⟨t, ht, -⟩ := hgenesis
    obtain ⟨rfl, -, -, -, hle⟩ := (P.pow.deriveTarget_eq_some_iff _ t).mp ht
    exact setCompact_le_setCompact_getCompact hle hp.2.2.1
  | k + 1 =>
    setCompact_getCompact_mono (P.pow.retarget_le_powLimit _ _) hp.2.2.1

end HeaderChainParams

namespace PowParams

/-- If the minimum-difficulty walk from a header at height `h` returns some
bits, they are the bits of a header at index `i` of the list that starts with
that header, with `i` at most `h % interval`: the walk never leaves the
period it starts in. -/
theorem minDifficultyWalk_eq_some (p : PowParams) :
    (h : Nat) → (header : BlockHeader) → (rest : List BlockHeader) → {b : UInt32} →
      p.minDifficultyWalk h header rest = some b →
      ∃ i y, (header :: rest)[i]? = some y ∧ y.bits = b ∧ i ≤ h % p.interval
  | h, header, [], b, hw => by
    unfold minDifficultyWalk at hw
    split_ifs at hw with hc
    exact ⟨0, header, rfl, Option.some.inj hw, Nat.zero_le _⟩
  | h, header, parent :: rest, b, hw => by
    unfold minDifficultyWalk at hw
    split_ifs at hw with hc
    · obtain ⟨i, y, hy, hb, hi⟩ := minDifficultyWalk_eq_some p (h - 1) parent rest hw
      refine ⟨i + 1, y, by simpa using hy, hb, ?_⟩
      have hr := hc.1
      rcases Nat.eq_zero_or_pos p.interval with hz | hpos
      · rw [hz, Nat.mod_zero] at hi hr ⊢
        omega
      · have h1 := Nat.div_add_mod h p.interval
        have h2 := Nat.mod_lt h hpos
        have hsub : h - 1 = (h % p.interval - 1) + p.interval * (h / p.interval) := by omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hi
        omega
    · exact ⟨0, header, rfl, Option.some.inj hw, Nat.zero_le _⟩

end PowParams

/-- If `i` is at most `h % n`, then `h - i` and `h` have the same quotient by
`n`. -/
private theorem sub_div_eq_of_le_mod {h i n : Nat} (hi : i ≤ h % n) : (h - i) / n = h / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have h1 := Nat.div_add_mod h n
    have hsub : h - i = (h % n - i) + n * (h / n) := by omega
    rw [hsub, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by have := Nat.mod_lt h hpos; omega),
      Nat.zero_add]

namespace ValidHeaderChain

variable {P : HeaderChainParams}

open HeaderChainParams

private theorem minimalTarget_le_aux (hp : P.pow.RetargetArithmeticBounded)
    (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis) (hretarget : P.pow.noRetargeting = false) :
    (n : Nat) → ∀ {header : BlockHeader} {rest : List BlockHeader}, rest.length = n →
      ValidHeaderChain P (header :: rest) →
      P.minimalTarget (n / P.pow.interval) ≤ setCompact header.bits := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro header rest hlen hv
  -- Every header below the top one satisfies the claim at its own height.
  have hdeep : ∀ {i : Nat} {y : BlockHeader}, rest[i]? = some y →
      P.minimalTarget ((n - (i + 1)) / P.pow.interval) ≤ setCompact y.bits := by
    intro i y hy
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    have hsplit : header :: rest = (header :: rest.take i) ++ (rest[i] :: rest.drop (i + 1)) := by
      rw [List.cons_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    rw [hsplit] at hv
    have hv' := of_append _ hv (List.cons_ne_nil _ _)
    have hl : (rest.drop (i + 1)).length = n - (i + 1) := by simp [hlen]
    exact ih _ (by omega) hl hv'
  -- Every header of the chain has a target at most the limit.
  have hlim : ∀ {i : Nat} {y : BlockHeader}, rest[i]? = some y →
      setCompact y.bits ≤ P.pow.powLimit := by
    intro i y hy
    obtain ⟨t, ht, -, hle⟩ := target_le_powLimit hgenesis hv y
      (List.mem_cons_of_mem _ (List.mem_of_getElem? hy))
    rw [((P.pow.deriveTarget_eq_some_iff _ t).mp ht).1] at hle
    exact hle
  cases rest with
  | nil =>
    subst hlen
    rw [show header = P.genesis from hv]
    exact Nat.le_of_eq (by simp [minimalTarget])
  | cons parent rest =>
    simp only [List.length_cons] at hlen
    subst hlen
    have hreq : P.pow.getNextWorkRequired rest.length (parent :: rest) header.time =
        some header.bits := by
      simpa using HeaderChainParams.headerRule_requiredBits hv.1
    by_cases hb : (rest.length + 1) % P.pow.interval = 0
    · -- A period boundary: the retarget starts from a header of the period.
      rw [P.pow.getNextWorkRequired_of_boundary hb, Option.map_eq_some_iff] at hreq
      obtain ⟨first, hfirst, hbits⟩ := hreq
      have hpos : 0 < P.pow.interval := by
        rcases Nat.eq_zero_or_pos P.pow.interval with hz | hpos
        · rw [hz, Nat.mod_zero] at hb
          omega
        · exact hpos
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hfirst
      simp only [List.length_cons] at hi
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hb
      have hq1 : 1 ≤ q := by
        rcases q with _ | q
        · simp at hq
        · omega
      have hk : (rest.length + 1) / P.pow.interval = (q - 1) + 1 := by
        rw [hq, Nat.mul_div_cancel_left _ hpos]
        omega
      have hfirstDiv : (rest.length + 1 - (P.pow.interval - 1 + 1)) / P.pow.interval = q - 1 := by
        rw [hq, Nat.sub_add_cancel hpos, ← Nat.mul_sub_one, Nat.mul_div_cancel_left _ hpos]
      have hparentDiv : (rest.length + 1 - (0 + 1)) / P.pow.interval = q - 1 := by
        have hsplit : rest.length + 1 - (0 + 1) =
            (P.pow.interval - 1) + P.pow.interval * (q - 1) := by
          rw [Nat.mul_sub_one, ← hq]
          omega
        rw [hsplit, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hparent := hdeep (i := 0) rfl
      have hfirstLe := hdeep hfirst
      rw [hparentDiv] at hparent
      rw [hfirstDiv] at hfirstLe
      -- The starting target of the retarget is at least the smallest target.
      set base := if P.pow.enforceBip94 then first.bits else parent.bits with hbase
      have hbaseLe : P.minimalTarget (q - 1) ≤ setCompact base := by
        rw [hbase]
        split_ifs
        · exact hfirstLe
        · exact hparent
      have hbaseLim : setCompact base ≤ P.pow.powLimit := by
        rw [hbase]
        split_ifs
        · exact hlim hfirst
        · exact hlim (i := 0) rfl
      obtain ⟨hlo, hhi⟩ := P.pow.clampedTimespan_mem parent.time first.time
      rw [hk, ← hbits]
      change P.minimalTarget (q - 1 + 1) ≤
        setCompact (if P.pow.noRetargeting then parent.bits else
          getCompact (P.pow.retarget (setCompact base)
            (P.pow.clampedTimespan parent.time first.time)))
      simp only [hretarget, Bool.false_eq_true, ↓reduceIte]
      refine setCompact_getCompact_mono ?_
        (lt_of_le_of_lt (P.pow.retarget_le_powLimit _ _) hp.2.2.1)
      exact (hp.retarget_mono_left hbaseLe hbaseLim (by omega)).trans
        (hp.retarget_mono hbaseLim hlo hhi)
    · -- Off a boundary: the limit's bits, or the bits of a header of the period.
      have hk : (rest.length + 1) / P.pow.interval = rest.length / P.pow.interval := by
        have := sub_div_eq_of_le_mod (h := rest.length + 1) (i := 1) (n := P.pow.interval)
          (by omega)
        simpa using this.symm
      have hwalk : ∀ {i : Nat} {y : BlockHeader}, (parent :: rest)[i]? = some y →
          i ≤ rest.length % P.pow.interval →
          P.minimalTarget ((rest.length + 1) / P.pow.interval) ≤ setCompact y.bits := by
        intro i y hy hi
        have h := hdeep hy
        rw [show rest.length + 1 - (i + 1) = rest.length - i by omega,
          sub_div_eq_of_le_mod hi] at h
        rw [hk]
        exact h
      unfold PowParams.getNextWorkRequired at hreq
      simp only [ne_eq, hb, not_false_eq_true, ite_true] at hreq
      split_ifs at hreq with hmin htime
      · rw [← Option.some.inj hreq]
        exact minimalTarget_le_setCompact_powLimitCompact hp hgenesis _
      · obtain ⟨i, y, hy, hbits, hi⟩ := P.pow.minDifficultyWalk_eq_some _ _ _ hreq
        rw [← hbits]
        exact hwalk hy hi
      · rw [← Option.some.inj hreq]
        exact hwalk (i := 0) rfl (Nat.zero_le _)

/-- If the parameters satisfy `RetargetArithmeticBounded`, the genesis header
satisfies the proof-of-work rule, and the no-retargeting flag is clear, then
in a valid chain a header with `k` retargets below it, `k` being its height
`rest.length` divided by the interval, has a target at least the smallest
target after `k` retargets. -/
theorem minimalTarget_le (hp : P.pow.RetargetArithmeticBounded)
    (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis) (hretarget : P.pow.noRetargeting = false)
    {header : BlockHeader} {rest : List BlockHeader} (hv : ValidHeaderChain P (header :: rest)) :
    P.minimalTarget (rest.length / P.pow.interval) ≤ setCompact header.bits :=
  minimalTarget_le_aux hp hgenesis hretarget _ rfl hv

/-- Under the same hypotheses, a header with `k` retargets below it has work
at most the work of the smallest target after `k` retargets. -/
theorem blockProof_le_minimalTarget (hp : P.pow.RetargetArithmeticBounded)
    (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis) (hretarget : P.pow.noRetargeting = false)
    {header : BlockHeader} {rest : List BlockHeader} (hv : ValidHeaderChain P (header :: rest)) :
    blockProof header.bits ≤ workOfTarget (P.minimalTarget (rest.length / P.pow.interval)) := by
  obtain ⟨t, ht, -, -⟩ := target_le_powLimit hgenesis hv header List.mem_cons_self
  rw [blockProof_of_deriveTarget ht, ((P.pow.deriveTarget_eq_some_iff _ t).mp ht).1]
  exact workOfTarget_antitone (minimalTarget_le hp hgenesis hretarget hv)

/-- Under the same hypotheses, the work of a valid chain is at most
`maxChainWork` of its length. -/
theorem chainWork_le_maxChainWork (hp : P.pow.RetargetArithmeticBounded)
    (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis) (hretarget : P.pow.noRetargeting = false) :
    {headers : List BlockHeader} → ValidHeaderChain P headers →
      chainWork headers ≤ P.maxChainWork headers.length
  | [header], hv => by
    have h := blockProof_le_minimalTarget hp hgenesis hretarget hv
    have hs := P.maxChainWork_succ 0
    have h0 : P.maxChainWork 0 = 0 := by simp [maxChainWork]
    simp only [chainWork, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_div] at h hs ⊢
    omega
  | header :: parent :: rest, hv => by
    have h := blockProof_le_minimalTarget hp hgenesis hretarget hv
    have ih := chainWork_le_maxChainWork hp hgenesis hretarget hv.2
    have hs := P.maxChainWork_succ (parent :: rest).length
    simp only [chainWork, List.map_cons, List.sum_cons, List.length_cons] at h ih hs ⊢
    omega

/-- Under the same hypotheses, if the work bound at `n` headers is below
`2 ^ 256`, every valid chain of at most `n` headers has work below
`2 ^ 256`. -/
theorem chainWork_lt_of_maxChainWork_lt (hp : P.pow.RetargetArithmeticBounded)
    (hgenesis : P.pow.proofOfWorkRule.Holds P.genesis) (hretarget : P.pow.noRetargeting = false)
    {n : Nat} (hmax : P.maxChainWork n < 2 ^ 256) {headers : List BlockHeader}
    (hv : ValidHeaderChain P headers) (hlen : headers.length ≤ n) :
    chainWork headers < 2 ^ 256 :=
  (chainWork_le_maxChainWork hp hgenesis hretarget hv).trans_lt
    ((P.maxChainWork_mono hlen).trans_lt hmax)

end ValidHeaderChain

end BtcLean.Consensus
