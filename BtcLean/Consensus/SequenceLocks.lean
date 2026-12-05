import BtcLean.Consensus.Ancestor
import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Consensus.ChainParams
import BtcLean.Consensus.Header.Timestamp
/-!
  # BIP68 sequence locks (`bad-txns-nonfinal`, relative lock times)

  Bitcoin Core v28.0's `ConnectBlock` rejects a block with
  `bad-txns-nonfinal` when a transaction that is not a coinbase fails
  `SequenceLocks(tx, nLockTimeFlags, prevheights, *pindex)`
  (`src/validation.cpp:2638-2646`). `prevheights[j]` is the height of the
  coin input `j` spends, read from the coins view as updated by the earlier
  transactions of the block, so a coin created earlier in the same block has
  the block's height. `nLockTimeFlags` contains `LOCKTIME_VERIFY_SEQUENCE`
  when the CSV deployment is active at the block
  (`src/validation.cpp:2581-2585`); CSV is buried, so that is `height >=
  CSVHeight`, 419,328 on mainnet.

  `SequenceLocks` is `EvaluateSequenceLocks` of `CalculateSequenceLocks`
  (`src/consensus/tx_verify.cpp:39-110`), transcribed here as
  `calculateSequenceLocks`, `evaluateSequenceLocks` and `sequenceLocks`:

  * The lock pair starts at `(-1, -1)`. It changes only when the flag is set
    and `tx.version >= 2`; in v28.0 `version` is a `uint32_t`
    (`src/primitives/transaction.h:308, 381`), so the comparison is
    unsigned, as it is on `TxBody.version : UInt32` here.
  * An input whose sequence has the disable bit (`1 << 31`) set is skipped.
  * An input with the type bit (`1 << 22`) set gives a time lock:
    the median time past of the ancestor at `max(nCoinHeight - 1, 0)` plus
    `(nSequence & 0xffff) << 9`, minus one. The maximum with `0` is natural
    number subtraction here.
  * Any other input gives a height lock: `nCoinHeight + (nSequence & 0xffff)
    - 1`.
  * The pair takes the maximum of each kind.
  * The evaluation fails when the height lock is at least the block's height
    or the time lock is at least the median time past of the parent.

  The pair is an `Int × Int`, so `-1` means "no lock" as in Core. Core's
  arithmetic is in `int` and `int64_t`; the shift is done on a `uint32_t`
  whose value is at most `0xffff << 9`, below `2 ^ 32`; heights are below
  `2 ^ 31 - 2 ^ 16` on any chain Core accepts and times are `uint32_t`
  values, so none of Core's operations overflow, and `Int` gives the same
  values.

  The ancestor's median time past is `ancestorMedianTimePast` of
  `Consensus/Ancestor.lean`, over the block's height and its previous
  headers tip-first. The block rule `sequenceLocksRule` takes the height,
  the previous headers, the block, and one coin list per transaction, as
  `UtxoSet.blockSpentCoins?` computes them, and reads the coin heights from
  `Provenance.height`. Core asserts that a transaction has one previous
  height per input (`tx_verify.cpp:41`); the rule requires the same of every
  transaction that is not a coinbase, as `SpentCoinsAligned`, and
  `spentCoinsAligned_of_blockSpentCoins?` shows that the coins
  `blockSpentCoins?` computes satisfy it. The coinbase is skipped, as Core
  skips it (`if (!tx.IsCoinBase())`, `validation.cpp:2618`).

  Checked claims:

  * `calculateSequenceLocks_of_not_enforced`, `sequenceLocks_of_not_enforced`:
    without the flag, or with a version below 2, the pair is `(-1, -1)` and
    the check passes.
  * `sequenceLocks_of_disabled`: if every input has the disable bit set, the
    check passes.
  * `sequenceLocks_iff`: when enforced, the check passes exactly when every
    input without the disable bit satisfies its lock: a time lock when the
    ancestor's median time past plus the lock in seconds is at most the
    parent's median time past, a height lock when the coin height plus the
    lock is at most the block's height.
  * `sequenceLocks_heightLock_iff`: when enforced, a transaction with one
    input carrying a height lock of `n` blocks passes exactly when the block
    height is at least the coin height plus `n`.
  * `evaluateSequenceLocks_mono`: a lock pair that passes at one height and
    median time past passes at every larger height and median time past.
  * `sequenceLocks_of_append`: a transaction whose check passes at a height
    still passes on top of more headers at the correspondingly larger
    height, when the extended list satisfies the timestamp rule, the height
    is positive, and no coin is above the old height.
  * `spentCoinsAligned_of_blockSpentCoins?`: the coins `blockSpentCoins?`
    computes have one list per transaction and one coin per input of every
    transaction that is not a coinbase.
  * `sequenceLocksRule_holds_of_lt`: below the CSV height the block rule
    holds for aligned coins.
-/

namespace BtcLean.Consensus

/-- `CTxIn::SEQUENCE_LOCKTIME_DISABLE_FLAG = 1U << 31`: an input whose
sequence has this bit set has no relative lock
(`src/primitives/transaction.h:98`). -/
def sequenceLockTimeDisableFlag : UInt32 := 0x80000000

/-- `CTxIn::SEQUENCE_LOCKTIME_TYPE_FLAG = 1 << 22`: a relative lock with this
bit set is measured in time, otherwise in blocks
(`src/primitives/transaction.h:104`). -/
def sequenceLockTimeTypeFlag : UInt32 := 0x00400000

/-- `CTxIn::SEQUENCE_LOCKTIME_MASK = 0x0000ffff`: the bits of the sequence
that hold the lock's value (`src/primitives/transaction.h:109`). -/
def sequenceLockTimeMask : UInt32 := 0x0000ffff

/-- `CTxIn::SEQUENCE_LOCKTIME_GRANULARITY = 9`: a time lock's value is in
units of `2 ^ 9 = 512` seconds (`src/primitives/transaction.h:119`). -/
def sequenceLockTimeGranularity : Nat := 9

/-- The value of a relative lock, `nSequence & SEQUENCE_LOCKTIME_MASK`. -/
def relativeLockValue (sequence : UInt32) : Nat :=
  (sequence &&& sequenceLockTimeMask).toNat

/-- The value of a time lock in seconds, `(nSequence &
SEQUENCE_LOCKTIME_MASK) << SEQUENCE_LOCKTIME_GRANULARITY`. -/
def relativeLockSeconds (sequence : UInt32) : Nat :=
  relativeLockValue sequence <<< sequenceLockTimeGranularity

/-- One iteration of the loop of `CalculateSequenceLocks`
(`tx_verify.cpp:58-91`) for an input and the height of the coin it spends:
skip the input when its disable bit is set; with the type bit set, raise
the time lock to the ancestor's median time past plus the lock in seconds,
minus one; otherwise raise the height lock to the coin height plus the
lock, minus one. `ancestorTime a` is the median time past of the ancestor
at height `a`. -/
def sequenceLockStep (ancestorTime : Nat → Nat) (lockPair : Int × Int)
    (entry : TxIn × Nat) : Int × Int :=
  if entry.1.sequence &&& sequenceLockTimeDisableFlag ≠ 0 then lockPair
  else if entry.1.sequence &&& sequenceLockTimeTypeFlag ≠ 0 then
    (lockPair.1, max lockPair.2
      ((ancestorTime (entry.2 - 1) : Int) + (relativeLockSeconds entry.1.sequence : Int) - 1))
  else
    (max lockPair.1 ((entry.2 : Int) + (relativeLockValue entry.1.sequence : Int) - 1),
      lockPair.2)

/-- `CalculateSequenceLocks(tx, flags, prevHeights, block)`
(`tx_verify.cpp:39-94`): `(-1, -1)` unless `enforce` (the
`LOCKTIME_VERIFY_SEQUENCE` flag) is set and the version is at least 2, and
otherwise the loop `sequenceLockStep` over the inputs paired with their
coin heights, from `(-1, -1)`. -/
def calculateSequenceLocks (enforce : Bool) (body : TxBody) (coinHeights : List Nat)
    (ancestorTime : Nat → Nat) : Int × Int :=
  if enforce && decide (2 ≤ body.version.toNat) then
    (body.inputs.val.zip coinHeights).foldl (sequenceLockStep ancestorTime) (-1, -1)
  else (-1, -1)

/-- `EvaluateSequenceLocks(block, lockPair)` (`tx_verify.cpp:96-104`) for a
block at `height` whose parent has median time past `parentTime`: false
when the height lock is at least `height` or the time lock is at least
`parentTime`. -/
def evaluateSequenceLocks (height parentTime : Nat) (lockPair : Int × Int) : Bool :=
  !(decide ((height : Int) ≤ lockPair.1) || decide ((parentTime : Int) ≤ lockPair.2))

/-- `SequenceLocks(tx, flags, prevHeights, block)` (`tx_verify.cpp:106-109`)
for a block at `height` with previous headers `previous` (tip-first): the
lock pair computed with the ancestors' median times past, evaluated at the
height and the parent's median time past. -/
def sequenceLocks (enforce : Bool) (body : TxBody) (coinHeights : List Nat) (height : Nat)
    (previous : List BlockHeader) : Bool :=
  evaluateSequenceLocks height (medianTimePast previous)
    (calculateSequenceLocks enforce body coinHeights (ancestorMedianTimePast height previous))

/-- The condition one input and its coin height impose: if the input's
disable bit is clear, then with the type bit set the ancestor's median time
past plus the lock in seconds is at most `parentTime`, and with it clear the
coin height plus the lock is at most `height`. -/
def RelativeLockPassed (height parentTime : Nat) (ancestorTime : Nat → Nat)
    (entry : TxIn × Nat) : Prop :=
  entry.1.sequence &&& sequenceLockTimeDisableFlag = 0 →
    (entry.1.sequence &&& sequenceLockTimeTypeFlag ≠ 0 →
        ancestorTime (entry.2 - 1) + relativeLockSeconds entry.1.sequence ≤ parentTime)
      ∧ (entry.1.sequence &&& sequenceLockTimeTypeFlag = 0 →
        entry.2 + relativeLockValue entry.1.sequence ≤ height)

/-! ## The calculation and the evaluation -/

/-- Without the flag, or with a version below 2, the lock pair is
`(-1, -1)`. -/
theorem calculateSequenceLocks_of_not_enforced {enforce : Bool} {body : TxBody}
    (h : enforce = false ∨ body.version.toNat < 2) (coinHeights : List Nat)
    (ancestorTime : Nat → Nat) :
    calculateSequenceLocks enforce body coinHeights ancestorTime = (-1, -1) := by
  unfold calculateSequenceLocks
  rcases h with h | h
  · simp [h]
  · have hlt : ¬ 2 ≤ body.version.toNat := by omega
    simp [hlt]

/-- The pair `(-1, -1)` passes the evaluation at every height and median
time past. -/
theorem evaluateSequenceLocks_noLock (height parentTime : Nat) :
    evaluateSequenceLocks height parentTime (-1, -1) = true := by
  simp only [evaluateSequenceLocks, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_le]
  omega

/-- A lock pair that passes the evaluation at a height and a median time
past passes it at every height and median time past at least as large. -/
theorem evaluateSequenceLocks_mono {height height' parentTime parentTime' : Nat}
    {lockPair : Int × Int} (h : evaluateSequenceLocks height parentTime lockPair = true)
    (hheight : height ≤ height') (htime : parentTime ≤ parentTime') :
    evaluateSequenceLocks height' parentTime' lockPair = true := by
  simp only [evaluateSequenceLocks, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_le] at h ⊢
  omega

/-- Without the flag, or with a version below 2, the check passes. -/
theorem sequenceLocks_of_not_enforced {enforce : Bool} {body : TxBody}
    (h : enforce = false ∨ body.version.toNat < 2) (coinHeights : List Nat) (height : Nat)
    (previous : List BlockHeader) :
    sequenceLocks enforce body coinHeights height previous = true := by
  unfold sequenceLocks
  rw [calculateSequenceLocks_of_not_enforced h]
  exact evaluateSequenceLocks_noLock _ _

/-- The loop leaves the pair unchanged when every input has the disable bit
set. -/
theorem foldl_sequenceLockStep_of_disabled (ancestorTime : Nat → Nat) (lockPair : Int × Int)
    {entries : List (TxIn × Nat)}
    (h : ∀ entry ∈ entries, entry.1.sequence &&& sequenceLockTimeDisableFlag ≠ 0) :
    entries.foldl (sequenceLockStep ancestorTime) lockPair = lockPair := by
  induction entries generalizing lockPair with
  | nil => rfl
  | cons entry entries ih =>
    rw [List.foldl_cons, sequenceLockStep]
    simp only [ne_eq, h entry (by simp), not_false_eq_true, ↓reduceIte]
    exact ih lockPair fun e he => h e (by simp [he])

/-- If every input has the disable bit set, the check passes. -/
theorem sequenceLocks_of_disabled (enforce : Bool) {body : TxBody}
    (h : ∀ input ∈ body.inputs.val, input.sequence &&& sequenceLockTimeDisableFlag ≠ 0)
    (coinHeights : List Nat) (height : Nat) (previous : List BlockHeader) :
    sequenceLocks enforce body coinHeights height previous = true := by
  unfold sequenceLocks calculateSequenceLocks
  split
  · rw [foldl_sequenceLockStep_of_disabled _ _ fun entry hentry =>
      h entry.1 (List.of_mem_zip hentry).1]
    exact evaluateSequenceLocks_noLock _ _
  · exact evaluateSequenceLocks_noLock _ _

/-- One step of the loop gives a pair below `height` and `parentTime` exactly
when the pair before it is below them and the input satisfies
`RelativeLockPassed`. -/
theorem sequenceLockStep_lt_iff (height parentTime : Nat) (ancestorTime : Nat → Nat)
    (lockPair : Int × Int) (entry : TxIn × Nat) :
    ((sequenceLockStep ancestorTime lockPair entry).1 < height
        ∧ (sequenceLockStep ancestorTime lockPair entry).2 < parentTime) ↔
      (lockPair.1 < height ∧ lockPair.2 < parentTime
        ∧ RelativeLockPassed height parentTime ancestorTime entry) := by
  unfold sequenceLockStep RelativeLockPassed
  by_cases hdisable : entry.1.sequence &&& sequenceLockTimeDisableFlag = 0
  · by_cases htype : entry.1.sequence &&& sequenceLockTimeTypeFlag = 0
    · simp [hdisable, htype, max_lt_iff]
      omega
    · simp [hdisable, htype, max_lt_iff]
      omega
  · simp [hdisable]

/-- The pair the loop computes from `lockPair` is below `height` and
`parentTime` exactly when `lockPair` is and every input satisfies
`RelativeLockPassed`. -/
theorem foldl_sequenceLockStep_lt_iff (height parentTime : Nat) (ancestorTime : Nat → Nat)
    (entries : List (TxIn × Nat)) (lockPair : Int × Int) :
    ((entries.foldl (sequenceLockStep ancestorTime) lockPair).1 < height
        ∧ (entries.foldl (sequenceLockStep ancestorTime) lockPair).2 < parentTime) ↔
      (lockPair.1 < height ∧ lockPair.2 < parentTime
        ∧ ∀ entry ∈ entries, RelativeLockPassed height parentTime ancestorTime entry) := by
  induction entries generalizing lockPair with
  | nil => simp
  | cons entry entries ih =>
    rw [List.foldl_cons, ih, List.forall_mem_cons, ← and_assoc, sequenceLockStep_lt_iff]
    tauto

/-- When the flag is set and the version is at least 2, the check passes
exactly when every input, paired with its coin height, satisfies
`RelativeLockPassed` at the block's height, the parent's median time past,
and the ancestors' median times past. -/
theorem sequenceLocks_iff {body : TxBody} (hversion : 2 ≤ body.version.toNat)
    (coinHeights : List Nat) (height : Nat) (previous : List BlockHeader) :
    sequenceLocks true body coinHeights height previous = true ↔
      ∀ entry ∈ body.inputs.val.zip coinHeights,
        RelativeLockPassed height (medianTimePast previous)
          (ancestorMedianTimePast height previous) entry := by
  unfold sequenceLocks calculateSequenceLocks
  simp only [Bool.true_and, decide_eq_true_eq, hversion, ↓reduceIte]
  simp only [evaluateSequenceLocks, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_le]
  rw [foldl_sequenceLockStep_lt_iff]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨by omega, by omega, h⟩

/-- When the flag is set and the version is at least 2, a transaction with
one input, whose sequence has the disable and type bits clear, spending a
coin at `coinHeight` passes exactly when the block's height is at least
`coinHeight` plus the lock value. -/
theorem sequenceLocks_heightLock_iff {body : TxBody} {input : TxIn}
    (hversion : 2 ≤ body.version.toNat) (hinputs : body.inputs.val = [input])
    (hdisable : input.sequence &&& sequenceLockTimeDisableFlag = 0)
    (htype : input.sequence &&& sequenceLockTimeTypeFlag = 0)
    (coinHeight height : Nat) (previous : List BlockHeader) :
    sequenceLocks true body [coinHeight] height previous = true ↔
      coinHeight + relativeLockValue input.sequence ≤ height := by
  rw [sequenceLocks_iff hversion, hinputs]
  simp [RelativeLockPassed, hdisable, htype]

/-- The loop gives the same pair for two ancestor-time functions that agree
at the height below every coin height it reads. -/
theorem foldl_sequenceLockStep_congr {ancestorTime ancestorTime' : Nat → Nat}
    (lockPair : Int × Int) {entries : List (TxIn × Nat)}
    (h : ∀ entry ∈ entries, ancestorTime (entry.2 - 1) = ancestorTime' (entry.2 - 1)) :
    entries.foldl (sequenceLockStep ancestorTime) lockPair =
      entries.foldl (sequenceLockStep ancestorTime') lockPair := by
  induction entries generalizing lockPair with
  | nil => rfl
  | cons entry entries ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ fun e he => h e (by simp [he])]
    unfold sequenceLockStep
    rw [h entry (by simp)]

/-- If a transaction passes the check at a positive height `height` with
previous headers `previous`, no coin height is above `height`, and the
headers `newer ++ previous` satisfy the timestamp rule throughout, then it
passes with the same flag at height `height + newer.length` with previous
headers `newer ++ previous`. -/
theorem sequenceLocks_of_append {enforce : Bool} {body : TxBody} {coinHeights : List Nat}
    {height : Nat} {previous : List BlockHeader} (newer : List BlockHeader)
    (hchain : TimestampsAfterMedian (newer ++ previous)) (hpos : 0 < height)
    (hcoins : ∀ coinHeight ∈ coinHeights, coinHeight ≤ height)
    (h : sequenceLocks enforce body coinHeights height previous = true) :
    sequenceLocks enforce body coinHeights (height + newer.length) (newer ++ previous) = true := by
  unfold sequenceLocks at h ⊢
  have hpair : calculateSequenceLocks enforce body coinHeights
        (ancestorMedianTimePast (height + newer.length) (newer ++ previous)) =
      calculateSequenceLocks enforce body coinHeights (ancestorMedianTimePast height previous) := by
    unfold calculateSequenceLocks
    split
    · refine foldl_sequenceLockStep_congr _ fun entry hentry => ?_
      have hle := hcoins entry.2 (List.of_mem_zip hentry).2
      exact ancestorMedianTimePast_append newer previous (by omega)
    · rfl
  rw [hpair]
  exact evaluateSequenceLocks_mono h (Nat.le_add_right _ _)
    (medianTimePast_le_of_timestampsAfterMedian newer previous hchain)

/-! ## The block rule -/

/-- The coin lists of a block are aligned with its transactions: one list
per transaction, and one coin per input of every transaction that is not a
coinbase (Core's `assert(prevHeights.size() == tx.vin.size())`,
`tx_verify.cpp:41`). -/
def SpentCoinsAligned (txs : List Tx) (spentCoins : List (List Coin)) : Prop :=
  spentCoins.length = txs.length
    ∧ ∀ entry ∈ txs.zip spentCoins, ¬ entry.1.Coinbase →
      entry.2.length = entry.1.body.inputs.val.length

/-- Whether coin lists are aligned with transactions is decidable. -/
instance instDecidableSpentCoinsAligned (txs : List Tx) (spentCoins : List (List Coin)) :
    Decidable (SpentCoinsAligned txs spentCoins) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The coins `blockSpentCoins?` computes for a block's transactions, when
it succeeds, are aligned with them. -/
theorem spentCoinsAligned_of_blockSpentCoins? {utxos : UtxoSet} {height : Nat} {txs : List Tx}
    {spentCoins : List (List Coin)} (h : utxos.blockSpentCoins? height txs = some spentCoins) :
    SpentCoinsAligned txs spentCoins := by
  obtain ⟨hlength, hall⟩ := UtxoSet.blockSpentCoins?_eq_some_iff.mp h
  refine ⟨hlength, fun entry hentry hcoinbase => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hentry
  simp only [List.length_zip] at hi
  have hcoins := hall i (by omega) (by omega)
  simp only [List.getElem_zip] at hcoinbase ⊢
  unfold Tx.inputCoins? at hcoins
  simp only [hcoinbase, ↓reduceIte] at hcoins
  exact (Tx.spentCoins?_eq_some_iff.mp hcoins).length_eq.symm

/-- Core's BIP68 check of a block (`bad-txns-nonfinal`,
`src/validation.cpp:2581-2585, 2638-2646`) over its height, its previous
headers tip-first, the block, and one coin list per transaction: the coin
lists are aligned with the transactions, and every transaction that is not
a coinbase passes `sequenceLocks` with the flag set from the CSV height on
and the coins' heights. -/
def sequenceLocksRule (p : ChainParams) :
    Rule (Nat × List BlockHeader × Block × List (List Coin)) :=
  Rule.ofDecidable fun input =>
    SpentCoinsAligned input.2.2.1.txs.val input.2.2.2
      ∧ ∀ entry ∈ input.2.2.1.txs.val.zip input.2.2.2, ¬ entry.1.Coinbase →
        sequenceLocks (decide (p.scriptFlags.checkSequenceVerifyHeight ≤ input.1)) entry.1.body
          (entry.2.map (·.provenance.height)) input.1 input.2.1 = true

/-- Below the CSV height the block rule holds for every block whose coin
lists are aligned with its transactions. -/
theorem sequenceLocksRule_holds_of_lt (p : ChainParams) {height : Nat}
    (previous : List BlockHeader) {b : Block} {spentCoins : List (List Coin)}
    (haligned : SpentCoinsAligned b.txs.val spentCoins)
    (hlt : height < p.scriptFlags.checkSequenceVerifyHeight) :
    (sequenceLocksRule p).Holds (height, previous, b, spentCoins) := by
  refine ⟨haligned, fun entry _ _ => sequenceLocks_of_not_enforced (.inl ?_) _ _ _⟩
  simpa using hlt

end BtcLean.Consensus
