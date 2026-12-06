import BtcLean.Block.BlockHeader
import BtcLean.Consensus.Pow.Params
/-!
  # Difficulty adjustment

  Bitcoin Core v28.0 computes the `nBits` a block must carry in
  `GetNextWorkRequired` (`src/pow.cpp:13-47`) and checks it in
  `ContextualCheckBlockHeader` (`src/validation.cpp:4167-4168`,
  `bad-diffbits`).

  Off a period boundary (the new block's height is not a multiple of the
  interval, 2016 on mainnet) the required bits are the previous block's
  bits. With `fPowAllowMinDifficultyBlocks` (testnet) a block timestamped
  more than twice the spacing after its parent may use the limit, and
  otherwise the required bits are those of the last block that is at a
  period boundary or does not carry the limit (`src/pow.cpp:21-36`).

  At a boundary Core takes the ancestor `interval - 1` blocks back from the
  previous block, the first block of the period, and calls
  `CalculateNextWorkRequired` (`src/pow.cpp:49-84`). The actual timespan is
  measured from that first block to the last block of the period, so it
  spans `interval - 1` block intervals, not `interval`; this is Core's
  behaviour and is kept. The timespan is clamped to
  `[nPowTargetTimespan / 4, nPowTargetTimespan * 4]`. The new target is the
  last block's decoded target (the first block's under `enforce_BIP94`)
  multiplied by the clamped timespan and divided by the target timespan in
  256-bit arithmetic, then lowered to the limit, then encoded with
  `GetCompact`. Under `fPowNoRetargeting` the previous bits are kept.

  Two details of Core's arithmetic are kept exactly. The multiplication
  `bnNew *= nActualTimespan` selects `base_uint::operator*=(uint32_t)`
  (`src/arith_uint256.cpp:47-57`), so the timespan is reduced modulo
  `2 ^ 32`, and the product is reduced modulo `2 ^ 256`. The decoded target
  is taken from `SetCompact` without its flags. On mainnet neither reduction
  changes anything when the previous target is at most the limit:
  the clamped timespan is at most 4,838,400, below `2 ^ 23`, and the limit is
  below `2 ^ 224`, so the product is below `2 ^ 247`
  (`mainnet_retarget_bounds`). For an arbitrary `nBits` that never passed
  the proof-of-work check, the product can wrap, and the model wraps.

  `PermittedDifficultyTransition` (`src/pow.cpp:86-135`) is the check Core
  applies to headers during headers presync: at a boundary the new target
  must lie between the rounded targets of the smallest and largest
  timespans, and off a boundary the bits must not change.

  The previous headers are a tip-first list whose head is the block at
  `lastHeight`. Heights are inputs here and are not authenticated against
  the headers. The minimum-difficulty walk returns `none` when the list
  runs out before Core's loop would stop, and a boundary returns `none` when
  the list holds fewer than `interval` headers.

  Checked claims:

  * `PowParams.clampedTimespan_mem`: the clamped timespan lies in
    `[timespan / 4, timespan * 4]`.
  * `PowParams.getNextWorkRequired_of_not_boundary`: without minimum
    difficulty blocks, off a boundary the required bits are the previous
    header's.
  * `PowParams.getNextWorkRequired_of_boundary`: at a boundary the required
    bits are `calculateNextWorkRequired` of the previous header and the
    header `interval - 1` back.
  * `PowParams.getNextWorkRequired_eq_of_head_eq`: without minimum difficulty
    blocks, the required bits depend only on the previous header and the
    header `interval - 1` back, and not on the new header's time.
  * `PowParams.mainnet_retarget_bounds`: on mainnet, if the previous target
    is at most the limit, the next bits are `getCompact x` for some `x` with
    `old / 4 ≤ x ≤ old * 4` and `x ≤ powLimit`.
  * `PowParams.mainnet_calculateNextWorkRequired_le_powLimit`: on mainnet the
    next target is never above the limit.
  * `PowParams.mainnet_calculateNextWorkRequired_le_mul_four`,
    `PowParams.mainnet_calculateNextWorkRequired_lower`: with the compact
    rounding, the next target is at most four times the previous one and
    at least `(old / 4) * 2 ^ 15 / (2 ^ 15 + 1)`.
  * `PowParams.mainnet_retarget_mono`: on mainnet, for a previous target at
    most the limit, the retargeted value does not decrease as the timespan
    grows within the clamped range.
  * `PowParams.mainnet_permittedDifficultyTransition_calculateNextWorkRequired`:
    on mainnet, at a boundary, for a previous target at most the limit, the
    bits `calculateNextWorkRequired` returns pass
    `permittedDifficultyTransition`.
  * `PowParams.mainnet_retargetBounded`: mainnet satisfies
    `PowParams.RetargetBounded`, the side conditions of the general theorems
    below.
  * `PowParams.retarget_le_powLimit`, `PowParams.retarget_mono`: for any
    parameters the retargeted value is at most the limit, and under
    `RetargetBounded` it does not decrease as the timespan grows within the
    clamped range.
  * `PowParams.permittedDifficultyTransition_calculateNextWorkRequired`: for
    any parameters satisfying `RetargetBounded`, at a boundary, for a
    previous target at most the limit, the bits `calculateNextWorkRequired`
    returns pass `permittedDifficultyTransition`. Under BIP94 without
    minimum difficulty blocks this needs the first header of the period to
    carry the previous header's bits; with minimum difficulty blocks the
    check accepts everything.

  * `PowParams.RetargetBounded.retargetArithmeticBounded`,
    `PowParams.mainnet_retargetArithmeticBounded`: `RetargetBounded` implies
    the weaker `RetargetArithmeticBounded`, and mainnet satisfies it (by
    `decide`).
  * `PowParams.RetargetArithmeticBounded.retarget_mono`,
    `PowParams.RetargetArithmeticBounded.retarget_mono_left`: under the
    weaker predicate the retargeted value does not decrease as the timespan
    grows or as the previous target grows.
  * `PowParams.RetargetArithmeticBounded.permittedDifficultyTransition_calculateNextWorkRequired`:
    the general theorem under the weaker predicate, which also covers the
    no-retargeting flag without the minimum-difficulty flag.

  `RetargetBounded` requires the no-retargeting flag to come with the
  minimum-difficulty flag, as on regtest, Core's only network with that
  flag. `RetargetArithmeticBounded` drops that requirement and asks only for
  a positive target timespan when the no-retargeting flag is set. Then
  `calculateNextWorkRequired` returns the previous bits unchanged, and the
  check passes because a decoded target is unchanged by encoding and
  decoding again (`Pow.setCompact_getCompact_setCompact`), so rounding the
  bounds through the compact encoding never moves them past it
  (`Pow.setCompact_le_setCompact_getCompact`). No Core network uses that
  combination of flags; the theorem covers it so the predicate needs no
  flag condition beyond the positive timespan.

  The three mainnet lemmas `mainnet_retarget_mono`,
  `mainnet_retarget_le_powLimit` and
  `mainnet_permittedDifficultyTransition_calculateNextWorkRequired` predate
  the general theorems and are their instances at `mainnet_retargetBounded`.
  They are kept with their own proofs.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

namespace PowParams

/-- The actual timespan of a period clamped as Core clamps it: the last
block's time minus the first block's time, raised to `timespan / 4` if below
it, then lowered to `timespan * 4` if above it (`src/pow.cpp:55-59`). -/
def clampedTimespan (p : PowParams) (lastTime firstTime : UInt32) : Nat :=
  let actual : Int := (lastTime.toNat : Int) - firstTime.toNat
  let raised : Int := if actual < (p.targetTimespan / 4 : Nat) then (p.targetTimespan / 4 : Nat)
    else actual
  let lowered : Int := if (p.targetTimespan * 4 : Nat) < raised then (p.targetTimespan * 4 : Nat)
    else raised
  lowered.toNat

/-- A target scaled by a timespan as Core scales it: multiplied by the
timespan reduced modulo `2 ^ 32` in 256-bit arithmetic, divided by the target
timespan, and lowered to the limit (`src/pow.cpp:77-81`). -/
def retarget (p : PowParams) (base timespan : Nat) : Nat :=
  let scaled := base * (timespan % 2 ^ 32) % 2 ^ 256 / p.targetTimespan
  if p.powLimit < scaled then p.powLimit else scaled

/-- `CalculateNextWorkRequired`: the bits after a period whose last header is
`last` and whose first header is `first` (`src/pow.cpp:49-84`). -/
def calculateNextWorkRequired (p : PowParams) (last first : BlockHeader) : UInt32 :=
  if p.noRetargeting then last.bits
  else
    getCompact (p.retarget (setCompact (if p.enforceBip94 then first.bits else last.bits))
      (p.clampedTimespan last.time first.time))

/-- `PermittedDifficultyTransition`: whether `newBits` may follow `oldBits`
at `height` (`src/pow.cpp:86-135`). -/
def permittedDifficultyTransition (p : PowParams) (height : Nat) (oldBits newBits : UInt32) :
    Bool :=
  if p.allowMinDifficultyBlocks then true
  else if height % p.interval = 0 then
    let observed := setCompact newBits
    let largest := setCompact (getCompact (p.retarget (setCompact oldBits) (p.targetTimespan * 4)))
    let smallest := setCompact (getCompact (p.retarget (setCompact oldBits) (p.targetTimespan / 4)))
    decide (observed ≤ largest) && decide (smallest ≤ observed)
  else oldBits == newBits

/-- The minimum-difficulty walk of `GetNextWorkRequired`
(`src/pow.cpp:31-34`): from the header at `height`, step to its parent while
the height is not a period boundary and the bits are the limit's; return the
bits reached, or `none` when the list ends before the walk stops. -/
def minDifficultyWalk (p : PowParams) : Nat → BlockHeader → List BlockHeader → Option UInt32
  | height, header, [] =>
    if height % p.interval ≠ 0 ∧ header.bits = p.powLimitCompact then none else some header.bits
  | height, header, parent :: rest =>
    if height % p.interval ≠ 0 ∧ header.bits = p.powLimitCompact then
      minDifficultyWalk p (height - 1) parent rest
    else some header.bits

/-- `GetNextWorkRequired`: the bits a header with time `newTime` must carry
after the tip-first headers `prev`, whose head is at `lastHeight`; `none`
when `prev` holds too few headers (`src/pow.cpp:13-47`). -/
def getNextWorkRequired (p : PowParams) (lastHeight : Nat) (prev : List BlockHeader)
    (newTime : UInt32) : Option UInt32 :=
  match prev with
  | [] => none
  | last :: rest =>
    if (lastHeight + 1) % p.interval ≠ 0 then
      if p.allowMinDifficultyBlocks then
        if last.time.toNat + p.targetSpacing * 2 < newTime.toNat then some p.powLimitCompact
        else p.minDifficultyWalk lastHeight last rest
      else some last.bits
    else ((last :: rest)[p.interval - 1]?).map (p.calculateNextWorkRequired last)

/-! ## Shape of the rule -/

/-- The clamped timespan lies in `[timespan / 4, timespan * 4]`. -/
theorem clampedTimespan_mem (p : PowParams) (lastTime firstTime : UInt32) :
    p.targetTimespan / 4 ≤ p.clampedTimespan lastTime firstTime ∧
      p.clampedTimespan lastTime firstTime ≤ p.targetTimespan * 4 := by
  unfold clampedTimespan
  simp only
  split_ifs <;> omega

/-- Without minimum difficulty blocks, off a period boundary the required bits
are the previous header's. -/
theorem getNextWorkRequired_of_not_boundary (p : PowParams)
    (hmin : p.allowMinDifficultyBlocks = false)
    {lastHeight : Nat} (h : (lastHeight + 1) % p.interval ≠ 0) (last : BlockHeader)
    (rest : List BlockHeader) (newTime : UInt32) :
    p.getNextWorkRequired lastHeight (last :: rest) newTime = some last.bits := by
  simp [getNextWorkRequired, h, hmin]

/-- At a period boundary the required bits are `calculateNextWorkRequired` of
the previous header and the header `interval - 1` back, or `none` when there
is no such header. -/
theorem getNextWorkRequired_of_boundary (p : PowParams) {lastHeight : Nat}
    (h : (lastHeight + 1) % p.interval = 0) (last : BlockHeader) (rest : List BlockHeader)
    (newTime : UInt32) :
    p.getNextWorkRequired lastHeight (last :: rest) newTime =
      ((last :: rest)[p.interval - 1]?).map (p.calculateNextWorkRequired last) := by
  simp [getNextWorkRequired, h]

/-- Without minimum difficulty blocks, two header lists with the same head and
the same header `interval - 1` back give the same required bits, whatever the
new header's time. -/
theorem getNextWorkRequired_eq_of_head_eq (p : PowParams)
    (hmin : p.allowMinDifficultyBlocks = false)
    (lastHeight : Nat) {last : BlockHeader} {rest₁ rest₂ : List BlockHeader}
    (hfirst : (last :: rest₁)[p.interval - 1]? = (last :: rest₂)[p.interval - 1]?)
    (newTime₁ newTime₂ : UInt32) :
    p.getNextWorkRequired lastHeight (last :: rest₁) newTime₁ =
      p.getNextWorkRequired lastHeight (last :: rest₂) newTime₂ := by
  by_cases h : (lastHeight + 1) % p.interval = 0
  · rw [getNextWorkRequired_of_boundary p h, getNextWorkRequired_of_boundary p h, hfirst]
  · rw [getNextWorkRequired_of_not_boundary p hmin h, getNextWorkRequired_of_not_boundary p hmin h]

/-! ## Mainnet bounds -/

/-- On mainnet, if the previous target `old` is at most the limit, the target
`retarget` computes from it over a timespan of the clamped range is some `x`
with `old / 4 ≤ x ≤ old * 4` and `x ≤ powLimit`; in particular Core's 256-bit
product does not wrap. -/
theorem mainnet_retarget_bounds {old timespan : Nat} (hold : old ≤ mainnet.powLimit)
    (hlo : 302400 ≤ timespan) (hhi : timespan ≤ 4838400) :
    old / 4 ≤ mainnet.retarget old timespan ∧ mainnet.retarget old timespan ≤ old * 4 ∧
      mainnet.retarget old timespan ≤ mainnet.powLimit := by
  have hlim : mainnet.powLimit = 2 ^ 224 - 1 := rfl
  have hT : mainnet.targetTimespan = 1209600 := rfl
  have hmod32 : timespan % 2 ^ 32 = timespan := Nat.mod_eq_of_lt (by omega)
  have hprod : old * timespan < 2 ^ 256 := by
    calc old * timespan ≤ (2 ^ 224 - 1) * 4838400 := Nat.mul_le_mul (hlim ▸ hold) hhi
      _ < 2 ^ 256 := by norm_num
  have hmod : old * timespan % 2 ^ 256 = old * timespan := Nat.mod_eq_of_lt hprod
  have hup : old * timespan / 1209600 ≤ old * 4 := by
    calc old * timespan / 1209600 ≤ old * 4838400 / 1209600 :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hhi)
      _ = old * 4 := by
          rw [show 4838400 = 4 * 1209600 by norm_num, ← mul_assoc,
            Nat.mul_div_cancel _ (by norm_num)]
  have hdown : old / 4 ≤ old * timespan / 1209600 := by
    calc old / 4 = old * 302400 / 1209600 := by
          rw [show 1209600 = 4 * 302400 by norm_num, Nat.mul_div_mul_right _ _ (by norm_num)]
      _ ≤ old * timespan / 1209600 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hlo)
  have hq : old / 4 ≤ old := Nat.div_le_self _ _
  unfold retarget
  simp only [hmod32, hmod, hT]
  split_ifs with h
  · exact ⟨by omega, by omega, le_rfl⟩
  · exact ⟨hdown, hup, by omega⟩

/-- On mainnet the clamped timespan lies in `[302400, 4838400]`. -/
theorem mainnet_clampedTimespan_mem (lastTime firstTime : UInt32) :
    302400 ≤ mainnet.clampedTimespan lastTime firstTime ∧
      mainnet.clampedTimespan lastTime firstTime ≤ 4838400 :=
  mainnet.clampedTimespan_mem lastTime firstTime

/-- On mainnet, if the previous header's target `old` is at most the limit,
the next bits are `getCompact x` for some `x` with `old / 4 ≤ x ≤ old * 4`
and `x ≤ powLimit`. -/
theorem mainnet_calculateNextWorkRequired_bounds {last first : BlockHeader}
    (hold : setCompact last.bits ≤ mainnet.powLimit) :
    ∃ x, setCompact last.bits / 4 ≤ x ∧ x ≤ setCompact last.bits * 4 ∧ x ≤ mainnet.powLimit ∧
      mainnet.calculateNextWorkRequired last first = getCompact x := by
  obtain ⟨hlo, hhi⟩ := mainnet_clampedTimespan_mem last.time first.time
  obtain ⟨h₁, h₂, h₃⟩ := mainnet_retarget_bounds hold hlo hhi
  exact ⟨_, h₁, h₂, h₃, rfl⟩

/-- On mainnet the next target is never above the limit, whatever the previous
header's bits. -/
theorem mainnet_calculateNextWorkRequired_le_powLimit (last first : BlockHeader) :
    setCompact (mainnet.calculateNextWorkRequired last first) ≤ mainnet.powLimit := by
  have hx : mainnet.retarget (setCompact last.bits) (mainnet.clampedTimespan last.time first.time)
      ≤ mainnet.powLimit := by
    unfold retarget
    dsimp only
    split_ifs with h
    · exact le_rfl
    · omega
  have hlim : mainnet.powLimit < 2 ^ 256 := by
    rw [show mainnet.powLimit = 2 ^ 224 - 1 from rfl]; norm_num
  exact le_trans (setCompact_getCompact_le (lt_of_le_of_lt hx hlim)) hx

/-- On mainnet, if the previous header's target is at most the limit, the
next target is at most four times it. -/
theorem mainnet_calculateNextWorkRequired_le_mul_four {last first : BlockHeader}
    (hold : setCompact last.bits ≤ mainnet.powLimit) :
    setCompact (mainnet.calculateNextWorkRequired last first) ≤ setCompact last.bits * 4 := by
  obtain ⟨x, -, hx, hxl, he⟩ := mainnet_calculateNextWorkRequired_bounds (first := first) hold
  have hlim : mainnet.powLimit < 2 ^ 256 := by
    rw [show mainnet.powLimit = 2 ^ 224 - 1 from rfl]; norm_num
  rw [he]
  exact le_trans (setCompact_getCompact_le (lt_of_le_of_lt hxl hlim)) hx

/-- On mainnet, if the previous header's target `old` is at most the limit,
`(old / 4) * 2 ^ 15` is at most the next target times `2 ^ 15 + 1`: the next
target is at least a quarter of the previous one, less the compact
rounding. -/
theorem mainnet_calculateNextWorkRequired_lower {last first : BlockHeader}
    (hold : setCompact last.bits ≤ mainnet.powLimit) :
    setCompact last.bits / 4 * 2 ^ 15 ≤
      setCompact (mainnet.calculateNextWorkRequired last first) * (2 ^ 15 + 1) := by
  obtain ⟨x, hx, -, hxl, he⟩ := mainnet_calculateNextWorkRequired_bounds (first := first) hold
  have hlim : mainnet.powLimit < 2 ^ 256 := by
    rw [show mainnet.powLimit = 2 ^ 224 - 1 from rfl]; norm_num
  rw [he]
  exact le_trans (Nat.mul_le_mul_right _ hx)
    (mul_le_setCompact_getCompact (lt_of_le_of_lt hxl hlim))

/-- On mainnet, if the previous target `old` is at most the limit, the target
`retarget` computes from it does not decrease as the timespan grows, up to
the largest clamped timespan 4,838,400. -/
theorem mainnet_retarget_mono {old t₁ t₂ : Nat} (hold : old ≤ mainnet.powLimit)
    (h : t₁ ≤ t₂) (h₂ : t₂ ≤ 4838400) :
    mainnet.retarget old t₁ ≤ mainnet.retarget old t₂ := by
  have hlim : mainnet.powLimit = 2 ^ 224 - 1 := rfl
  have hmod (t : Nat) (ht : t ≤ 4838400) : old * (t % 2 ^ 32) % 2 ^ 256 = old * t := by
    rw [Nat.mod_eq_of_lt (by omega : t < 2 ^ 32)]
    apply Nat.mod_eq_of_lt
    calc old * t ≤ (2 ^ 224 - 1) * 4838400 := Nat.mul_le_mul (hlim ▸ hold) ht
      _ < 2 ^ 256 := by norm_num
  unfold retarget
  simp only [hmod t₁ (by omega), hmod t₂ h₂]
  have := Nat.div_le_div_right (c := mainnet.targetTimespan) (Nat.mul_le_mul_left old h)
  split_ifs <;> omega

/-- On mainnet the target `retarget` computes is at most the limit. -/
theorem mainnet_retarget_le_powLimit (old timespan : Nat) :
    mainnet.retarget old timespan ≤ mainnet.powLimit := by
  unfold retarget
  dsimp only
  split_ifs with h
  · exact le_rfl
  · omega

/-- On mainnet, at a period boundary, if the previous header's target is at
most the limit, the bits `calculateNextWorkRequired` returns are a permitted
transition from the previous header's bits: Core's headers-presync check
`PermittedDifficultyTransition` accepts every retarget the consensus rule
computes. -/
theorem mainnet_permittedDifficultyTransition_calculateNextWorkRequired {height : Nat}
    (hheight : height % mainnet.interval = 0) {last first : BlockHeader}
    (hold : setCompact last.bits ≤ mainnet.powLimit) :
    mainnet.permittedDifficultyTransition height last.bits
      (mainnet.calculateNextWorkRequired last first) = true := by
  obtain ⟨hlo, hhi⟩ := mainnet_clampedTimespan_mem last.time first.time
  have hlim : mainnet.powLimit < 2 ^ 256 := by
    rw [show mainnet.powLimit = 2 ^ 224 - 1 from rfl]; norm_num
  have hup := setCompact_getCompact_mono (mainnet_retarget_mono hold hhi le_rfl)
    (lt_of_le_of_lt (mainnet_retarget_le_powLimit _ 4838400) hlim)
  have hdown := setCompact_getCompact_mono (mainnet_retarget_mono hold hlo hhi)
    (lt_of_le_of_lt (mainnet_retarget_le_powLimit _ _) hlim)
  have hcalc : mainnet.calculateNextWorkRequired last first =
      getCompact (mainnet.retarget (setCompact last.bits)
        (mainnet.clampedTimespan last.time first.time)) := rfl
  rw [hcalc]
  have hmin : mainnet.allowMinDifficultyBlocks = false := rfl
  simp only [permittedDifficultyTransition, hmin, hheight, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hup, hdown⟩

/-! ## Any parameters with bounded retarget arithmetic -/

/-- The side conditions under which `calculateNextWorkRequired` always passes
`permittedDifficultyTransition`: the largest clamped timespan fits in 32 bits,
the limit times that timespan fits in 256 bits, the limit itself fits in 256
bits, and the no-retargeting flag is set only together with the
minimum-difficulty flag, as on Core's regtest, the one network that sets
it. -/
def RetargetBounded (p : PowParams) : Prop :=
  p.targetTimespan * 4 < 2 ^ 32 ∧ p.powLimit * (p.targetTimespan * 4) < 2 ^ 256 ∧
    p.powLimit < 2 ^ 256 ∧ (p.noRetargeting = true → p.allowMinDifficultyBlocks = true)

/-- The mainnet parameters satisfy `RetargetBounded`. -/
theorem mainnet_retargetBounded : mainnet.RetargetBounded := by
  refine ⟨by decide, by decide, by decide, fun h => absurd h (by decide)⟩

/-- The target `retarget` computes is at most the limit. -/
theorem retarget_le_powLimit (p : PowParams) (old timespan : Nat) :
    p.retarget old timespan ≤ p.powLimit := by
  unfold retarget
  dsimp only
  split_ifs with h
  · exact le_rfl
  · omega

/-- Under `RetargetBounded`, for a previous target `old` at most the limit,
the target `retarget` computes does not decrease as the timespan grows, up to
the largest clamped timespan `targetTimespan * 4`. -/
theorem retarget_mono {p : PowParams} (hp : p.RetargetBounded) {old t₁ t₂ : Nat}
    (hold : old ≤ p.powLimit) (h : t₁ ≤ t₂) (h₂ : t₂ ≤ p.targetTimespan * 4) :
    p.retarget old t₁ ≤ p.retarget old t₂ := by
  obtain ⟨h32, h256, -, -⟩ := hp
  have hmod (t : Nat) (ht : t ≤ p.targetTimespan * 4) : old * (t % 2 ^ 32) % 2 ^ 256 = old * t := by
    rw [Nat.mod_eq_of_lt (by omega : t < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul hold ht) h256)
  unfold retarget
  simp only [hmod t₁ (by omega), hmod t₂ h₂]
  have := Nat.div_le_div_right (c := p.targetTimespan) (Nat.mul_le_mul_left old h)
  split_ifs <;> omega

/-- For parameters satisfying `RetargetBounded`, at a period boundary, if the
previous header's target is at most the limit, and under BIP94 without
minimum difficulty blocks the first header of the period carries the
previous header's bits, then the bits `calculateNextWorkRequired` returns are
a permitted transition from the previous header's bits. With minimum
difficulty blocks the check accepts everything. -/
theorem permittedDifficultyTransition_calculateNextWorkRequired {p : PowParams}
    (hp : p.RetargetBounded) {height : Nat} (hheight : height % p.interval = 0)
    {last first : BlockHeader} (hold : setCompact last.bits ≤ p.powLimit)
    (hbip94 : p.enforceBip94 = true → p.allowMinDifficultyBlocks = false →
      first.bits = last.bits) :
    p.permittedDifficultyTransition height last.bits (p.calculateNextWorkRequired last first) =
      true := by
  cases hmin : p.allowMinDifficultyBlocks
  · have hretarget : p.noRetargeting = false := by
      cases hr : p.noRetargeting
      · rfl
      · exact absurd (hp.2.2.2 hr) (by simp [hmin])
    have hbase : (if p.enforceBip94 then first.bits else last.bits) = last.bits := by
      cases hb : p.enforceBip94
      · rfl
      · exact hbip94 hb hmin
    obtain ⟨hlo, hhi⟩ := p.clampedTimespan_mem last.time first.time
    have hlim := hp.2.2.1
    have hup := setCompact_getCompact_mono (retarget_mono hp hold hhi le_rfl)
      (lt_of_le_of_lt (p.retarget_le_powLimit _ _) hlim)
    have hdown := setCompact_getCompact_mono (retarget_mono hp hold hlo hhi)
      (lt_of_le_of_lt (p.retarget_le_powLimit _ _) hlim)
    simp only [calculateNextWorkRequired, hretarget, hbase, permittedDifficultyTransition, hmin,
      hheight, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hup, hdown⟩
  · simp [permittedDifficultyTransition, hmin]

/-! ## The no-retargeting flag without minimum difficulty blocks -/

/-- The side conditions under which `calculateNextWorkRequired` always passes
`permittedDifficultyTransition`, weaker than `RetargetBounded`: the largest
clamped timespan fits in 32 bits, the limit times that timespan fits in 256
bits, the limit itself fits in 256 bits, and when the no-retargeting flag is
set either the minimum-difficulty flag is set too or the target timespan is
positive. Every Core network has a positive target timespan. -/
def RetargetArithmeticBounded (p : PowParams) : Prop :=
  p.targetTimespan * 4 < 2 ^ 32 ∧ p.powLimit * (p.targetTimespan * 4) < 2 ^ 256 ∧
    p.powLimit < 2 ^ 256 ∧
      (p.noRetargeting = true → p.allowMinDifficultyBlocks = true ∨ 0 < p.targetTimespan)

/-- Decides `RetargetArithmeticBounded` by comparing numbers and flags. -/
instance instDecidableRetargetArithmeticBounded (p : PowParams) :
    Decidable p.RetargetArithmeticBounded :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Parameters satisfying `RetargetBounded` satisfy
`RetargetArithmeticBounded`. -/
theorem RetargetBounded.retargetArithmeticBounded {p : PowParams} (hp : p.RetargetBounded) :
    p.RetargetArithmeticBounded :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun h => Or.inl (hp.2.2.2 h)⟩

/-- The mainnet parameters satisfy `RetargetArithmeticBounded`. -/
theorem mainnet_retargetArithmeticBounded : mainnet.RetargetArithmeticBounded := by
  decide

/-- Under `RetargetArithmeticBounded`, for a previous target `old` at most
the limit, the target `retarget` computes does not decrease as the timespan
grows, up to the largest clamped timespan `targetTimespan * 4`. -/
theorem RetargetArithmeticBounded.retarget_mono {p : PowParams} (hp : p.RetargetArithmeticBounded)
    {old t₁ t₂ : Nat} (hold : old ≤ p.powLimit) (h : t₁ ≤ t₂) (h₂ : t₂ ≤ p.targetTimespan * 4) :
    p.retarget old t₁ ≤ p.retarget old t₂ := by
  obtain ⟨h32, h256, -, -⟩ := hp
  have hmod (t : Nat) (ht : t ≤ p.targetTimespan * 4) : old * (t % 2 ^ 32) % 2 ^ 256 = old * t := by
    rw [Nat.mod_eq_of_lt (by omega : t < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul hold ht) h256)
  unfold retarget
  simp only [hmod t₁ (by omega), hmod t₂ h₂]
  have := Nat.div_le_div_right (c := p.targetTimespan) (Nat.mul_le_mul_left old h)
  split_ifs <;> omega

/-- Under `RetargetArithmeticBounded`, for previous targets `old₁ ≤ old₂` at
most the limit and a timespan of at most `targetTimespan * 4`, the target
`retarget` computes from `old₁` is at most the one it computes from
`old₂`. -/
theorem RetargetArithmeticBounded.retarget_mono_left {p : PowParams}
    (hp : p.RetargetArithmeticBounded) {old₁ old₂ t : Nat} (hold : old₁ ≤ old₂)
    (hold₂ : old₂ ≤ p.powLimit) (ht : t ≤ p.targetTimespan * 4) :
    p.retarget old₁ t ≤ p.retarget old₂ t := by
  obtain ⟨h32, h256, -, -⟩ := hp
  have hmod (old : Nat) (ho : old ≤ p.powLimit) : old * (t % 2 ^ 32) % 2 ^ 256 = old * t := by
    rw [Nat.mod_eq_of_lt (by omega : t < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul ho ht) h256)
  unfold retarget
  simp only [hmod old₁ (le_trans hold hold₂), hmod old₂ hold₂]
  have := Nat.div_le_div_right (c := p.targetTimespan) (Nat.mul_le_mul_right t hold)
  split_ifs <;> omega

/-- For parameters satisfying `RetargetArithmeticBounded`, at a period
boundary, if the previous header's target is at most the limit, and under
BIP94 without minimum difficulty blocks the first header of the period
carries the previous header's bits, then the bits `calculateNextWorkRequired`
returns are a permitted transition from the previous header's bits. This
covers the no-retargeting flag without the minimum-difficulty flag, where
the bits are kept and the check passes because a decoded target survives
the compact rounding of the bounds unchanged. -/
theorem RetargetArithmeticBounded.permittedDifficultyTransition_calculateNextWorkRequired
    {p : PowParams} (hp : p.RetargetArithmeticBounded) {height : Nat}
    (hheight : height % p.interval = 0) {last first : BlockHeader}
    (hold : setCompact last.bits ≤ p.powLimit)
    (hbip94 : p.enforceBip94 = true → p.allowMinDifficultyBlocks = false →
      first.bits = last.bits) :
    p.permittedDifficultyTransition height last.bits (p.calculateNextWorkRequired last first) =
      true := by
  cases hmin : p.allowMinDifficultyBlocks
  · have hlim := hp.2.2.1
    cases hr : p.noRetargeting
    · have hbase : (if p.enforceBip94 then first.bits else last.bits) = last.bits := by
        cases hb : p.enforceBip94
        · rfl
        · exact hbip94 hb hmin
      obtain ⟨hlo, hhi⟩ := p.clampedTimespan_mem last.time first.time
      have hup := setCompact_getCompact_mono (hp.retarget_mono hold hhi le_rfl)
        (lt_of_le_of_lt (p.retarget_le_powLimit _ _) hlim)
      have hdown := setCompact_getCompact_mono (hp.retarget_mono hold hlo hhi)
        (lt_of_le_of_lt (p.retarget_le_powLimit _ _) hlim)
      simp only [calculateNextWorkRequired, hr, hbase, permittedDifficultyTransition, hmin,
        hheight, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hup, hdown⟩
    · have hT : 0 < p.targetTimespan := by
        rcases hp.2.2.2 hr with h | h
        · simp [hmin] at h
        · exact h
      obtain ⟨h32, h256, -, -⟩ := hp
      set old := setCompact last.bits
      have hmod (t : Nat) (ht : t ≤ p.targetTimespan * 4) :
          old * (t % 2 ^ 32) % 2 ^ 256 = old * t := by
        rw [Nat.mod_eq_of_lt (by omega : t < 2 ^ 32)]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul hold ht) h256)
      have hlarge : old ≤ p.retarget old (p.targetTimespan * 4) := by
        unfold retarget
        simp only [hmod (p.targetTimespan * 4) le_rfl]
        have : old * (p.targetTimespan * 4) / p.targetTimespan = old * 4 := by
          rw [mul_comm p.targetTimespan 4, ← mul_assoc, Nat.mul_div_cancel _ hT]
        split_ifs <;> omega
      have hsmall : p.retarget old (p.targetTimespan / 4) ≤ old := by
        unfold retarget
        simp only [hmod (p.targetTimespan / 4) (by omega)]
        have : old * (p.targetTimespan / 4) / p.targetTimespan ≤ old :=
          (Nat.div_le_div_right (Nat.mul_le_mul_left old (Nat.div_le_self _ 4))).trans
            (Nat.mul_div_cancel old hT).le
        split_ifs <;> omega
      have hup := setCompact_le_setCompact_getCompact hlarge
        (lt_of_le_of_lt (p.retarget_le_powLimit _ _) hlim)
      have hdown := le_trans (setCompact_getCompact_le
        (lt_of_le_of_lt (p.retarget_le_powLimit _ _) hlim)) hsmall
      simp only [calculateNextWorkRequired, hr, permittedDifficultyTransition, hmin,
        hheight, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hup, hdown⟩
  · simp [permittedDifficultyTransition, hmin]

end PowParams

end BtcLean.Consensus
