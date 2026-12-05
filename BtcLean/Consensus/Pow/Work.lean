import BtcLean.Block.Chain
import BtcLean.Consensus.Pow.CheckProofOfWork
/-!
  # Block work and chain work

  Bitcoin Core v28.0's `GetBlockProof` (`src/chain.cpp:131-144`) is the
  expected number of hashes a block's target demands: `2 ^ 256 / (target + 1)`.
  It returns zero when `SetCompact` reports a negative or overflowing
  encoding or a zero target. As `2 ^ 256` does not fit in a 256-bit number,
  Core computes `(~target / (target + 1)) + 1`. `blockProof` transcribes that
  form: for a decoded target `t < 2 ^ 256` (`setCompact_lt`), `~t` is
  `2 ^ 256 - 1 - t`, and `t + 1` does not wrap (`setCompact_add_one_lt`).
  The final `+ 1` does not wrap either, as `blockProof_lt` shows.
  `GetBlockProof` does not compare the target with `powLimit`; a header's
  work is counted from its `nBits` alone.

  Core accumulates a block's work onto its parent's in a 256-bit number
  (`nChainWork`, `BlockManager::AddToBlockIndex` and
  `LoadBlockIndex`, `src/node/blockstorage.cpp:227,441`), so the sum wraps
  modulo `2 ^ 256`.
  `chainWork` is the unbounded sum over a tip-first header list, the quantity
  fork choice compares; `coreChainWork` is Core's step-by-step wrapped
  accumulation, and `coreChainWork_eq` shows it is `chainWork` modulo
  `2 ^ 256`. Nothing here proves a real chain's work stays below `2 ^ 256`; a
  single header with target 1 has work `2 ^ 255`.

  Checked claims:

  * `blockProof_eq_workOfTarget`: for an encoding with neither flag set and a
    nonzero target, Core's form equals `2 ^ 256 / (target + 1)`.
  * `blockProof_of_deriveTarget`: the same for a target that passed the
    range check of `CheckProofOfWork`.
  * `blockProof_pos`: such an encoding has positive work.
  * `blockProof_lt`: work is below `2 ^ 256`, so the final `+ 1` never wraps.
  * `workOfTarget_antitone`: a larger target has no more work.
  * `chainWork_append`, `Chain.work_append`: the work of stacked segments is
    the sum of their works.
  * `coreChainWork_eq`: Core's wrapped accumulation is the chain work modulo
    `2 ^ 256`.
-/

namespace BtcLean.Consensus.Pow

/-- The work of a target: `2 ^ 256 / (target + 1)`. -/
def workOfTarget (target : Nat) : Nat := 2 ^ 256 / (target + 1)

/-- The work of an encoding (`GetBlockProof`): zero when it is negative,
overflowing, or zero, and otherwise `(~target / (target + 1)) + 1`, with
`~target = 2 ^ 256 - 1 - target`. -/
def blockProof (nBits : UInt32) : Nat :=
  if compactNegative nBits || compactOverflow nBits || setCompact nBits == 0 then 0
  else (2 ^ 256 - 1 - setCompact nBits) / (setCompact nBits + 1) + 1

/-- For an encoding with neither flag set and a nonzero target, Core's
`(~target / (target + 1)) + 1` equals `2 ^ 256 / (target + 1)`. -/
theorem blockProof_eq_workOfTarget {nBits : UInt32} (hn : compactNegative nBits = false)
    (ho : compactOverflow nBits = false) (hz : setCompact nBits ≠ 0) :
    blockProof nBits = workOfTarget (setCompact nBits) := by
  have hlt := setCompact_add_one_lt nBits
  simp only [blockProof, hn, ho, Bool.false_or, beq_iff_eq, hz, ↓reduceIte, workOfTarget]
  rw [show 2 ^ 256 - 1 - setCompact nBits = 2 ^ 256 - (setCompact nBits + 1) by omega]
  exact (Nat.div_eq_sub_div (by omega) (by omega)).symm

/-- An encoding with neither flag set and a nonzero target has positive
work. -/
theorem blockProof_pos {nBits : UInt32} (hn : compactNegative nBits = false)
    (ho : compactOverflow nBits = false) (hz : setCompact nBits ≠ 0) : 0 < blockProof nBits := by
  simp [blockProof, hn, ho, hz]

/-- The work of an encoding whose range check passed with target `t` is
`2 ^ 256 / (t + 1)`. -/
theorem blockProof_of_deriveTarget {p : PowParams} {nBits : UInt32} {t : Nat}
    (h : p.deriveTarget nBits = some t) : blockProof nBits = workOfTarget t := by
  obtain ⟨rfl, hn, ho, hz, -⟩ := (p.deriveTarget_eq_some_iff nBits t).mp h
  exact blockProof_eq_workOfTarget hn ho (by omega)

/-- The work of an encoding is below `2 ^ 256`. -/
theorem blockProof_lt (nBits : UInt32) : blockProof nBits < 2 ^ 256 := by
  by_cases hc : compactNegative nBits || compactOverflow nBits || setCompact nBits == 0
  · simp only [blockProof, hc, ↓reduceIte]
    positivity
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
    obtain ⟨⟨hn, ho⟩, hz⟩ := hc
    rw [blockProof_eq_workOfTarget hn ho hz, workOfTarget]
    have : 2 ≤ setCompact nBits + 1 := by omega
    exact lt_of_le_of_lt (Nat.div_le_div_left this (by norm_num)) (by norm_num)

/-- A larger target has no more work. -/
theorem workOfTarget_antitone : Antitone workOfTarget := fun _ _ h =>
  Nat.div_le_div_left (Nat.succ_le_succ h) (Nat.succ_pos _)

/-- The work of a tip-first header list: the sum of its headers' work. -/
def chainWork (headers : List BlockHeader) : Nat :=
  (headers.map fun header => blockProof header.bits).sum

/-- Core's `nChainWork` over a tip-first header list: each header's work added
to the work below it in a 256-bit number, wrapping modulo `2 ^ 256`. -/
def coreChainWork (headers : List BlockHeader) : Nat :=
  headers.foldr (fun header below => (below + blockProof header.bits) % 2 ^ 256) 0

/-- The work of two concatenated header lists is the sum of their works. -/
theorem chainWork_append (upper lower : List BlockHeader) :
    chainWork (upper ++ lower) = chainWork upper + chainWork lower := by
  simp [chainWork]

/-- Core's wrapped accumulation is the chain work modulo `2 ^ 256`. -/
theorem coreChainWork_eq (headers : List BlockHeader) :
    coreChainWork headers = chainWork headers % 2 ^ 256 := by
  induction headers with
  | nil => simp [coreChainWork, chainWork]
  | cons header rest ih =>
    simp only [coreChainWork, chainWork, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.mod_add_mod, Nat.add_comm]

end BtcLean.Consensus.Pow

namespace BtcLean

open BtcLean.Consensus.Pow

/-- The work of a chain segment: the work of its headers. -/
def Chain.work {a t : Hash256} (c : Chain a t) : Nat := chainWork c.toList

/-- The work of stacked chain segments is the sum of their works. -/
theorem Chain.work_append {a m t : Hash256} (upper : Chain m t) (lower : Chain a m) :
    (upper.append lower).work = upper.work + lower.work := by
  simp only [Chain.work, Chain.toList_append, chainWork_append]

end BtcLean
