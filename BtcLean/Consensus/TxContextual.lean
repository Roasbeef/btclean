import BtcLean.Consensus.InputsValid
import BtcLean.Consensus.Limits
import BtcLean.Consensus.LockTime
import BtcLean.Consensus.TxContext
import BtcLean.Consensus.ScriptCheck
/-!
  # Contextual transaction premises

  The chain-contextual premises a non-coinbase transaction must establish while a
  candidate block is being checked against the UTXO set — Core's
  [`Consensus::CheckTxInputs`, Bitcoin Core v28.0, `tx_verify.cpp` lines
  164–204](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L164-L204),
  plus the rule that keeps the machine's insert-replaces path unreachable,
  and the absolute lock-time checker [`IsFinalTx`, lines
  17–37](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L17-L37),
  which the block rule `blockFinalityRule` (`Consensus/BlockFinality.lean`)
  runs on every transaction.
  These predicates are reusable steps inside block-extension validity, not a
  standalone consensus verdict for a transaction. Script validity is the
  `ScriptCheck` parameter; every rule here is script-agnostic.

  The enforced rule is the checker `Tx.isAdmissible`; `Tx.Admissible` is the
  specification it is proved to enforce (`Tx.isAdmissible_iff`), and its
  named fields are exactly the facts the action theorems consume. The five
  `CheckTxInputs` premises are not restated here: `Tx.Admissible` extends
  `Tx.InputsValid` (`Consensus/InputsValid.lean`), the form the block rule
  `BlockConnects` reads, and adds the no-overwrite and script fields.

  The absolute lock time is not a field. It was one, for non-coinbase
  transactions only and under a clock the caller supplied; no theorem read
  it beyond restating it, and Core's check is the block rule
  `blockFinalityRule`, which covers every transaction, the coinbase
  included, under the BIP113 cutoff. So it was retired, and with it the
  clock parameter of `Tx.Admissible`, `Tx.isAdmissible` and
  `UtxoSet.applyChecked`.

  BIP68 relative lock times are not part of this transaction-level rule:
  they need the heights of the spent coins and the median time past of
  their blocks, and the block rule `sequenceLocksRule`
  (`Consensus/SequenceLocks.lean`) checks them ([Bitcoin Core v28.0,
  `tx_verify.cpp` lines
  39–109](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L39-L109)).

  `creates_do_not_overwrite` is BIP30's content in current-state vocabulary: a
  transaction may not create an outpoint that *currently* holds an unspent
  coin (recreating a fully-spent outpoint is legal — it happened before
  BIP34). The two 2010 duplicate-coinbase blocks and Core's post-BIP34 skip
  of this check are activation history ([Bitcoin Core v28.0, `validation.cpp`
  lines 2495–2575](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2495-L2575)),
  owned by the block rule `bip30Rule` (`Consensus/Bip30.lean`); the rule
  itself is height-free.

  Why `creates_do_not_overwrite` stays beside `bip30Rule`. It is weaker
  than Core in coverage (non-coinbase transactions only) and stronger in
  scope (every height, against the running set after the earlier
  transactions of the block, with no exception schedule), and it is the
  freshness hypothesis of the exact accounting identity
  `UtxoSet.totalValue_apply_of_admissible` (`Consensus/ApplyChecked.lean`),
  through `Tx.creates_do_not_overwrite_after_spend`. `bip30Rule` cannot
  supply that hypothesis: it reads the set before the block, not the
  running set, and it is skipped between the BIP34 hash and
  `BIP34_IMPLIES_BIP30_LIMIT`. Removing the field would turn the identity
  into `UtxoSet.totalValue_apply` with the hypothesis left to the caller.
  On a valid chain the Core-side fact that no non-coinbase transaction
  recreates an unspent outpoint is `ValidChain.coreFresh`
  (`Consensus/ChainFreshOutpoints.lean`), and the block rule's relation to
  this field is stated in `Consensus/Bip30.lean`
  (`createsNoUnspent_running_of_createsNoUnspent`).

  Checked claims:

  * `TxBody.isLockTimeSatisfied_iff`: for an explicitly selected lock-time
    clock, the checker accepts exactly when the interpreted absolute lock is
    disabled or past, or every input carries the `sequenceFinal` sentinel.
  * `Tx.spentCoins_aligned`: under the existence rule, each spent coin is the
    lookup of the outpoint named by the corresponding input.
  * `Tx.spentCoins_length`: the aligned lists have equal length.
  * `Tx.isAdmissible_iff`: the checker accepts a transaction exactly when it
    satisfies the seven contextual rules — inputs exist, coinbase spends are
    mature, input value and fee stay within `maxMoney`, inputs cover outputs,
    no created outpoint is currently unspent, and every input passes the
    script judgment.
-/

namespace BtcLean

/-- The semantic absolute lock time interpreted from the body's raw wire
field. Relative lock times are per-input sequence semantics, checked by
`sequenceLocksRule` (`Consensus/SequenceLocks.lean`). -/
def TxBody.interpretedLockTime (body : TxBody) : Consensus.LockTime :=
  Consensus.LockTime.ofUInt32 body.lockTime

/-- Decide whether the transaction's absolute lock-time condition is satisfied
under an explicitly selected clock (Core calls this `IsFinalTx`): the
interpreted absolute lock is disabled or already
past, or every input overrides it with the `sequenceFinal` value ([Bitcoin Core
v28.0, `tx_verify.cpp` lines
17–37](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L17-L37)).
The block rule `blockFinalityRule` (`Consensus/BlockFinality.lean`) selects
`.blockTime` before BIP113 and `.medianTimePast` after it. -/
def TxBody.isLockTimeSatisfied (body : TxBody) (clock : LockTimeClock)
    (ctx : TxContext) : Bool :=
  body.interpretedLockTime.isPast ctx.height (ctx.timeFor clock)
    || body.inputs.val.all (·.sequence == Consensus.sequenceFinal)

/-- The specification `TxBody.isLockTimeSatisfied` enforces: the interpreted
absolute lock has passed under the selected clock, or every input carries the
`sequenceFinal` sentinel. -/
def TxBody.LockTimeSatisfied (body : TxBody) (clock : LockTimeClock)
    (ctx : TxContext) : Prop :=
  body.interpretedLockTime.Past ctx.height (ctx.timeFor clock)
    ∨ ∀ input ∈ body.inputs.val, input.sequence = Consensus.sequenceFinal

/-- The lock-time checker enforces exactly its specification:
`isLockTimeSatisfied` accepts a body in a context iff its `LockTimeSatisfied`
proposition holds there. -/
theorem TxBody.isLockTimeSatisfied_iff {body : TxBody} {clock : LockTimeClock}
    {ctx : TxContext} :
    body.isLockTimeSatisfied clock ctx = true ↔
      body.LockTimeSatisfied clock ctx := by
  simp [isLockTimeSatisfied, LockTimeSatisfied,
    Consensus.LockTime.isPast_iff, List.all_eq_true]

/-- The semantic lock-time specification is equivalent to Core's wire-shaped
`IsFinalTx` statement: zero lock time, raw threshold-selected comparison, or
the all-`sequenceFinal` override ([Bitcoin Core v28.0, `tx_verify.cpp` lines
17–37](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L17-L37)). -/
theorem TxBody.lockTimeSatisfied_iff_core {body : TxBody}
    {clock : LockTimeClock}
    {ctx : TxContext} :
    body.LockTimeSatisfied clock ctx ↔
      body.lockTime = 0
        ∨ body.lockTime.toNat <
          (if body.lockTime.toNat < Consensus.lockTimeThreshold
           then ctx.height else ctx.timeFor clock)
        ∨ ∀ input ∈ body.inputs.val,
          input.sequence = Consensus.sequenceFinal := by
  simp only [LockTimeSatisfied, interpretedLockTime,
    Consensus.LockTime.ofUInt32_past_iff]
  tauto

/-- The coins a transaction's inputs consume, in input order — total via
`filterMap`, aligned with the inputs whenever the existence rule holds
(`Tx.spentCoins_length`). -/
def Tx.spentCoins (tx : Tx) (utxos : UtxoSet) : List Coin :=
  tx.body.spends.filterMap fun o => utxos.lookup o

/-- Under the existence rule, the spent-coin list is pointwise aligned with
the inputs: each coin is exactly the lookup of the outpoint named by the
corresponding input. -/
theorem Tx.spentCoins_aligned {tx : Tx} {utxos : UtxoSet}
    (h : ∀ o ∈ tx.body.spends, o ∈ utxos) :
    List.Forall₂ (fun input coin =>
      utxos.lookup input.prevout = some coin)
      tx.body.inputs.val (tx.spentCoins utxos) := by
  have aligned : ∀ inputs : List TxIn,
      (∀ input ∈ inputs, input.prevout ∈ utxos) →
      List.Forall₂ (fun input coin =>
        utxos.lookup input.prevout = some coin)
        inputs ((inputs.map fun input => input.prevout).filterMap utxos.lookup) := by
    intro inputs
    induction inputs with
    | nil =>
        intro _
        exact .nil
    | cons input inputs ih =>
        intro hinputs
        have hmem : input.prevout ∈ utxos := hinputs input (by simp)
        have hsome := Finmap.lookup_isSome.mpr hmem
        cases hlookup : utxos.lookup input.prevout with
        | none => simp [hlookup] at hsome
        | some coin =>
            simp only [List.map_cons, List.filterMap_cons, hlookup]
            exact .cons hlookup
              (ih fun next hnext => hinputs next (by simp [hnext]))
  unfold spentCoins
  rw [TxBody.spends]
  exact aligned tx.body.inputs.val fun input hinput =>
    h input.prevout (by
      rw [TxBody.spends]
      exact List.mem_map.mpr ⟨input, hinput, rfl⟩)

/-- Under the existence rule there is one spent coin per input. This is the
length consequence of `Tx.spentCoins_aligned`. -/
theorem Tx.spentCoins_length {tx : Tx} {utxos : UtxoSet}
    (h : ∀ o ∈ tx.body.spends, o ∈ utxos) :
    (tx.spentCoins utxos).length = tx.body.inputs.val.length :=
  (Tx.spentCoins_aligned h).length_eq.symm

/-- Decide the contextual admissibility premises for one non-coinbase transaction
step over the UTXO set, script validity supplied as a parameter: inputs exist,
coinbase spends are mature, input value and fee stay within `maxMoney`, inputs
cover outputs, no created outpoint is currently overwritten, and every input
passes the script judgment. -/
def Tx.isAdmissible (scriptOk : ScriptCheck) (utxos : UtxoSet)
    (ctx : TxContext) (tx : Tx) : Bool :=
  tx.body.spends.all (fun o => (utxos.lookup o).isSome)
    && tx.body.spends.all
        (fun o => ((utxos.lookup o).map (·.isMature ctx.height)).getD true)
    && decide ((tx.body.spends.map utxos.valueAt).sum
        ≤ Consensus.maxMoney)
    && decide ((tx.body.outputs.val.map fun o => o.value.toNat).sum
        ≤ (tx.body.spends.map utxos.valueAt).sum)
    && decide ((tx.body.spends.map utxos.valueAt).sum
        - (tx.body.outputs.val.map fun o => o.value.toNat).sum
        ≤ Consensus.maxMoney)
    && tx.body.creates.all (fun entry => (utxos.lookup entry.1).isNone)
    && (List.range tx.body.inputs.val.length).all
        (fun i => scriptOk (tx.spentCoins utxos) i tx)

/-- The specification `Tx.isAdmissible` enforces — an abstract factoring of
Core's contextual checks for a non-coinbase transaction: the five
`CheckTxInputs` premises of `Tx.InputsValid`, then one field per remaining
rule; the fields are the facts the action theorems consume ([Bitcoin Core v28.0,
`tx_verify.cpp` lines
164–204](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L164-L204)). -/
structure Tx.Admissible (scriptOk : ScriptCheck) (utxos : UtxoSet)
    (ctx : TxContext) (tx : Tx) : Prop
    extends toInputsValid : tx.InputsValid utxos ctx.height where
  /-- Creating this transaction's outputs does not overwrite any currently
  unspent outpoint — BIP30's content; its historical carve-outs are the
  block rule's business (`bip30Rule`, `Consensus/Bip30.lean`; [Bitcoin Core
  v28.0, `validation.cpp` lines 2495–2575](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2495-L2575)).
  It is kept as the freshness hypothesis of the accounting identity; the
  module header says how it relates to `bip30Rule`. -/
  creates_do_not_overwrite :
    ∀ o ∈ tx.body.creates.map Prod.fst, o ∉ utxos
  /-- Every input satisfies the script judgment against the coins the
  transaction spends; Core invokes `CheckInputScripts` for every non-coinbase
  transaction while connecting a block ([Bitcoin Core v28.0, `validation.cpp`
  lines 2659–2671](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2659-L2671)). -/
  scripts_ok : ∀ i < tx.body.inputs.val.length,
    scriptOk (tx.spentCoins utxos) i tx = true

/-- The checker enforces exactly its specification: `isAdmissible` accepts a
transaction iff it is `Admissible`. -/
theorem Tx.isAdmissible_iff {scriptOk : ScriptCheck} {utxos : UtxoSet}
    {ctx : TxContext} {tx : Tx} :
    tx.isAdmissible scriptOk utxos ctx = true
      ↔ Tx.Admissible scriptOk utxos ctx tx := by
  simp only [isAdmissible, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hmem, hmature⟩, hinputBound⟩, hcover⟩, hfee⟩,
      habsent⟩, hscripts⟩
    refine ⟨⟨fun o ho => Finmap.lookup_isSome.mp (hmem o ho), ?_,
      hinputBound, hcover, hfee⟩, ?_, fun i hi => hscripts i hi⟩
    · intro o ho coin hcoin
      have hgetD := hmature o ho
      rw [hcoin] at hgetD
      exact Coin.isMature_iff.mp hgetD
    · intro o ho
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp ho
      have hnone := habsent entry hentry
      rw [Option.isNone_iff_eq_none, Finmap.lookup_eq_none] at hnone
      exact hnone
  · rintro ⟨⟨hmem, hmature, hinputBound, hcover, hfee⟩, habsent, hscripts⟩
    refine ⟨⟨⟨⟨⟨⟨fun o ho => Finmap.lookup_isSome.mpr (hmem o ho), ?_⟩,
      hinputBound⟩, hcover⟩, hfee⟩, ?_⟩,
      fun i hi => hscripts i hi⟩
    · intro o ho
      cases hcoin : utxos.lookup o with
      | none => rfl
      | some coin =>
          exact Coin.isMature_iff.mpr (hmature o ho coin hcoin)
    · intro entry hentry
      rw [Option.isNone_iff_eq_none, Finmap.lookup_eq_none]
      exact habsent _ (List.mem_map_of_mem hentry)

instance instDecidableAdmissible (scriptOk : ScriptCheck) (utxos : UtxoSet)
    (ctx : TxContext) :
    DecidablePred (Tx.Admissible scriptOk utxos ctx) :=
  fun _ => decidable_of_iff _ Tx.isAdmissible_iff

end BtcLean
