import BtcLean.Consensus.PreBip34CoinbaseRepeats
/-!
  # Coinbase maturity keeps a young coinbase's outputs in the coin set

  `Consensus/PreBip34CoinbaseRepeats.lean` assumes `RepeatPairsUnspent`:
  at each listed pair of heights, the repeating coinbase recreates only
  outpoints that are in the coin set before it. On mainnet the pairs are
  91,722/91,880 and 91,812/91,842. The second pair is 30 blocks apart,
  fewer than `coinbaseMaturity` (100), so on a valid chain nothing between
  the two blocks can have spent block 91,812's coinbase outputs. This module
  proves that, and restates the mainnet results with the data hypothesis
  for that pair replaced by a statement about one block.

  ## The argument

  Take block `m`'s coinbase and a later block `n` with `n ≤ m + 100`. Each
  output of the coinbase whose scriptPubKey is spendable enters Core's set
  when block `m` connects, stamped as a coinbase output at height `m + 1`.
  The invariant carried through the transactions of the blocks from `m` up
  to `n` is that the set holds a coin at the outpoint, stamped as a
  coinbase output from a height at least `m + 1`.

  * No transaction spends it. A transaction that is not coinbase-shaped
    must find a mature coin (`Tx.InputsValid.spends_mature`), and a
    coinbase coin from height at least `m + 1` is not mature at any height
    up to `m + 100`. A coinbase-shaped transaction spends only the null
    outpoint, whose index is `0xffffffff`; the coinbase's outputs have
    indices below 1,000,000, because its stripped size is at most
    1,000,000 bytes.
  * An overwrite keeps the invariant. A transaction creating the outpoint
    has the coinbase's txid, so without collisions it has the coinbase's
    body and is coinbase-shaped, and the coin it writes (if its output is
    spendable) is stamped as a coinbase output at the current height.
    Core's action does not insert an unspendable output, so then the old
    coin stays.

  The theorem needs no hypothesis about the chain's data beyond
  `NoTxidCollision`.

  ## Unspendable outputs

  Core's set never holds an outpoint whose output has an unspendable
  scriptPubKey (`ChainState.filteredOf_successors`). `RepeatPairsUnspent`,
  like `PreBip34CoinbaseRepeatsUnspent` and `CoinbaseNewOrOverwrites`,
  requires every outpoint the repeating coinbase creates to be in the set,
  unspendable or not. Without collisions the repeating coinbase has the
  earlier coinbase's body, so an unspendable output of the earlier coinbase
  makes `RepeatPairsUnspent` false at that pair. The maturity theorem here
  is therefore stated for the spendable outputs, and the restated mainnet
  results take, for the pair 91,812/91,842, the hypothesis
  `RepeatPairsSpendable`: every output of block 91,812's coinbase has a
  spendable scriptPubKey. `Tests/PreBip34Coinbases.lean` checks that on the
  real block.

  ## What remains assumed on mainnet

  `ValidChain.coreFresh_mainnet_of_preBip34DataMaturity` and
  `ValidChain.fresh_mainnet_of_preBip34DataMaturity` take
  `RepeatPairsUnspent` for the pair 91,722/91,880 alone. Those blocks are
  158 apart, more than the maturity, so the coinbase outputs of 91,722
  could have been spent between them; whether they were is a fact about
  the blocks in between. For the pair 91,812/91,842 they take
  `RepeatPairsSpendable`, a fact about block 91,812 alone. The other three
  hypotheses (`PreBip34RepeatPairs`, `PreBip34Indications`,
  `IndicatedCoinbasesDiffer`) are unchanged.

  Checked claims:

  * `UtxoSet.lookup_create_cases`: a coin the set holds after creating a
    list of keyed coins was held there before or is listed at that
    outpoint.
  * `ValidChain.coinbase_creates_mem_of_le_maturity`: on a valid chain
    without collisions, each output of block `m`'s coinbase whose
    scriptPubKey is spendable is in the coin set before every block `n`
    with `m < n ≤ m + 100`.
  * `ValidChain.repeat_creates_mem_of_le_maturity`: on such a chain, when
    block `n`'s coinbase has the txid of block `m`'s and `n ≤ m + 100`,
    every outpoint block `n`'s coinbase creates with a spendable output is
    in the coin set before block `n`.
  * `ValidChain.preBip34CoinbaseRepeatsUnspent_of_maturity`: the four data
    facts give `PreBip34CoinbaseRepeatsUnspent` with `RepeatPairsUnspent`
    needed only at the listed pairs more than 100 blocks apart, and
    `RepeatPairsSpendable` at the others.
  * `ValidChain.coreFresh_mainnet_of_preBip34DataMaturity`,
    `ValidChain.fresh_mainnet_of_preBip34DataMaturity`: the mainnet
    freshness results with `RepeatPairsUnspent` assumed only for
    91,722/91,880.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- At every listed pair of heights, every output of the earlier block's
coinbase has a spendable scriptPubKey. -/
def RepeatPairsSpendable (blocks : List Block) (repeats : List (Nat × Nat)) : Prop :=
  ∀ m n, (m + 1, n + 1) ∈ repeats → ∀ hm : m < blocks.length,
    ∀ earlier ∈ blocks[m].txs.val.head?, ∀ output ∈ earlier.body.outputs.val,
      output.scriptPubKey.isUnspendable = false

/-! ## Lookups after Core's action -/

/-- A coin the set holds at an outpoint after creating a list of keyed coins
was held there before, or is listed at that outpoint. -/
theorem _root_.BtcLean.UtxoSet.lookup_create_cases {utxos : UtxoSet}
    {coins : List (OutPoint × Coin)} {o : OutPoint} {c : Coin}
    (h : (utxos.create coins).lookup o = some c) : utxos.lookup o = some c ∨ (o, c) ∈ coins := by
  induction coins generalizing utxos with
  | nil => exact Or.inl h
  | cons hd tl ih =>
    change (UtxoSet.create (utxos.insert hd.1 hd.2) tl).lookup o = some c at h
    rcases ih h with hprev | htl
    · by_cases ho : o = hd.1
      · subst ho
        rw [Finmap.lookup_insert] at hprev
        cases hprev
        exact Or.inr (by simp)
      · rw [Finmap.lookup_insert_of_ne _ ho] at hprev
        exact Or.inl hprev
    · exact Or.inr (List.mem_cons_of_mem _ htl)

/-- After Core's action of a transaction with at most `2 ^ 32` outputs,
lookup at an outpoint it creates with a spendable output finds that output
stamped with the provenance. -/
private theorem lookup_applyCore_of_spendable {utxos : UtxoSet} {provenance : Provenance}
    {body : TxBody} (houtputs : body.outputs.val.length ≤ 2 ^ 32) {o : OutPoint} {out : TxOut}
    (hmem : (o, out) ∈ body.creates) (hspendable : out.scriptPubKey.isUnspendable = false) :
    (utxos.applyCore provenance body).lookup o = some ⟨out, provenance⟩ := by
  unfold UtxoSet.applyCore
  have hkeys : ((body.creates.map fun entry =>
      (entry.1, (⟨entry.2, provenance⟩ : Coin))).map Prod.fst).Nodup := by
    rw [TxBody.creates_stamped_keys]
    exact body.creates_keys_nodup houtputs
  have hfilterKeys : (((body.creates.map fun entry =>
      (entry.1, (⟨entry.2, provenance⟩ : Coin))).filter fun entry => entry.2.isSpendable).map
        Prod.fst).Nodup :=
    (List.filter_sublist.map Prod.fst).nodup hkeys
  refine UtxoSet.lookup_create_of_mem hfilterKeys (List.mem_filter.mpr ⟨?_, ?_⟩)
  · exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  · simp [Coin.isSpendable, hspendable]

/-! ## The coinbase's output indices -/

private theorem one_le_encode_length (output : TxOut) :
    1 ≤ (Serialize.Codec.encode output).length := by
  change 1 ≤ (Serialize.Codec.encode output.value
    ++ Serialize.Codec.encode output.scriptPubKey).length
  have hvalue : (Serialize.Codec.encode output.value).length = 8 :=
    Serialize.encodeBitVecLE_length 8 output.value.toBitVec
  simp only [List.length_append, hvalue]
  omega

private theorem length_le_encodeElems_length (outputs : List TxOut) :
    outputs.length ≤ (Serialize.encodeElems outputs).length := by
  induction outputs with
  | nil => rfl
  | cons output outputs ih =>
    simp only [List.length_cons, Serialize.encodeElems, List.length_append]
    have houtput := one_le_encode_length output
    omega

/-- A transaction whose stripped serialization fits within the stripped
transaction-size bound has at most 1,000,000 outputs. -/
private theorem outputs_length_le_million {tx : Tx}
    (h : tx.StrippedSizeLeMaxStrippedTransactionSize) :
    tx.body.outputs.val.length ≤ 1_000_000 := by
  have helems := length_le_encodeElems_length tx.body.outputs.val
  have houtputs :
      tx.body.outputs.val.length ≤ (Serialize.Codec.encode tx.body.outputs).length := by
    change tx.body.outputs.val.length ≤
      (CompactSize.encode (UInt64.ofNat tx.body.outputs.val.length)
        ++ Serialize.encodeElems tx.body.outputs.val).length
    simp only [List.length_append]
    omega
  have hbody : (Serialize.Codec.encode tx.body.outputs).length ≤ tx.strippedSize := by
    unfold Tx.strippedSize
    change (Serialize.Codec.encode tx.body.outputs).length ≤
      (Serialize.Codec.encode tx.body.version
        ++ (Serialize.Codec.encode tx.body.inputs
          ++ (Serialize.Codec.encode tx.body.outputs
            ++ Serialize.Codec.encode tx.body.lockTime))).length
    simp only [List.length_append]
    omega
  have hsize := h
  unfold Tx.StrippedSizeLeMaxStrippedTransactionSize maxStrippedTransactionSize at hsize
  omega

/-- An outpoint a transaction with at most 1,000,000 outputs creates is not
the null outpoint: its index is below 1,000,000. -/
private theorem ne_null_of_mem_creates {body : TxBody} {o : OutPoint} {out : TxOut}
    (h : (o, out) ∈ body.creates) (hlen : body.outputs.val.length ≤ 1_000_000) :
    o ≠ OutPoint.null := by
  simp only [TxBody.creates, List.mem_map] at h
  obtain ⟨entry, hentry, heq⟩ := h
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hentry)
  have ho : o = ⟨body.txid, UInt32.ofNat entry.2⟩ := (Prod.ext_iff.mp heq).1.symm
  subst ho
  intro hnull
  have hv := congrArg (fun o : OutPoint => o.vout.toNat) hnull
  simp only [OutPoint.null] at hv
  rw [UInt32.toNat_ofNat_of_lt' (show entry.2 < 4294967296 by omega)] at hv
  have : (0xffffffff : UInt32).toNat = 4294967295 := rfl
  omega

/-- A coinbase-shaped transaction spends only the null outpoint. -/
private theorem notMem_spends_of_coinbase {tx : Tx} (hcb : tx.Coinbase) {o : OutPoint}
    (hnull : o ≠ OutPoint.null) : o ∉ tx.body.spends := by
  unfold Tx.Coinbase at hcb
  unfold TxBody.spends
  revert hcb
  cases tx.body.inputs.val with
  | nil => simp
  | cons input rest =>
    cases rest with
    | nil =>
      intro hcb ho
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at ho
      exact hnull (ho.trans hcb)
    | cons _ _ => simp

/-! ## The invariant -/

/-- The set holds a coin at `o`, stamped as a coinbase output from a height
at least `low`. -/
private def HoldsCoinbaseFrom (utxos : UtxoSet) (o : OutPoint) (low : Nat) : Prop :=
  ∃ c, utxos.lookup o = some c ∧ c.provenance.coinbase = true ∧ low ≤ c.provenance.height

/-- Core's action of one transaction keeps the invariant, at a height from
`low` and below `low + coinbaseMaturity`, when the outpoint is not null, a
transaction that is not coinbase-shaped passes the input checks, and only a
coinbase-shaped transaction creates the outpoint. -/
private theorem holdsCoinbaseFrom_applyCore {utxos : UtxoSet} {o : OutPoint}
    {low height : Nat} {tx : Tx} (hinv : HoldsCoinbaseFrom utxos o low) (hlow : low ≤ height)
    (hyoung : height < low + coinbaseMaturity) (hnull : o ≠ OutPoint.null)
    (hinputs : ¬ tx.Coinbase → tx.InputsValid utxos height)
    (hcreates : o ∈ tx.body.creates.map Prod.fst → tx.Coinbase) :
    HoldsCoinbaseFrom (utxos.applyCore (tx.blockProvenance height) tx.body) o low := by
  obtain ⟨c, hc, hcb, hh⟩ := hinv
  have hspent : o ∉ tx.body.spends := by
    intro ho
    by_cases htx : tx.Coinbase
    · exact notMem_spends_of_coinbase htx hnull ho
    · have := (hinputs htx).spends_mature o ho c hc hcb
      omega
  have hpre : (utxos.spend tx.body.spends).lookup o = some c := by
    rw [UtxoSet.lookup_spend_of_notMem hspent, hc]
  have hmem : o ∈ utxos.applyCore (tx.blockProvenance height) tx.body := by
    unfold UtxoSet.applyCore
    exact UtxoSet.mem_create.mpr (Or.inl (Finmap.mem_iff.mpr ⟨c, hpre⟩))
  obtain ⟨c', hc'⟩ := Finmap.mem_iff.mp hmem
  refine ⟨c', hc', ?_⟩
  unfold UtxoSet.applyCore at hc'
  rcases UtxoSet.lookup_create_cases hc' with hold | hnew
  · rw [hpre] at hold
    cases hold
    exact ⟨hcb, hh⟩
  · obtain ⟨hstamped, -⟩ := List.mem_filter.mp hnew
    obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hstamped
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have htx := hcreates (List.mem_map_of_mem hentry)
    simp [Tx.blockProvenance, htx, hlow]

/-- Core's fold over the transactions of a block keeps the invariant from
the running view before transaction `j` to the one before every later
transaction, under the conditions of `holdsCoinbaseFrom_applyCore` for every
transaction. -/
private theorem holdsCoinbaseFrom_applyTxsCore_take {utxos : UtxoSet} {o : OutPoint}
    {low height : Nat} {txs : List Tx} (hlow : low ≤ height)
    (hyoung : height < low + coinbaseMaturity) (hnull : o ≠ OutPoint.null)
    (hinputs : BlockInputsValidCore utxos height txs)
    (hcreates : ∀ tx ∈ txs, o ∈ tx.body.creates.map Prod.fst → tx.Coinbase) {j : Nat}
    (hstart : HoldsCoinbaseFrom (utxos.applyTxsCore height (txs.take j)) o low) :
    ∀ i, j ≤ i → i ≤ txs.length →
      HoldsCoinbaseFrom (utxos.applyTxsCore height (txs.take i)) o low := by
  intro i hji
  induction i, hji using Nat.le_induction with
  | base => exact fun _ => hstart
  | succ i _ ih =>
    intro hi
    rw [List.take_succ_eq_append_getElem (by omega), UtxoSet.applyTxsCore_concat]
    exact holdsCoinbaseFrom_applyCore (ih (by omega)) hlow hyoung hnull
      (hinputs i (by omega)) (hcreates _ (List.getElem_mem _))

/-! ## A valid chain -/

section Chain

variable {pow : PowParams} {params : ChainParams} {genesis : Block} {blocks : List Block}

/-- The state before block `n` of a chain has next height `n + 1`. -/
private theorem height_take {n : Nat} (hn : n ≤ blocks.length) :
    ((ChainState.genesis params).successors (blocks.take n)).height = n + 1 := by
  rw [ChainState.height_successors, List.length_take, Nat.min_eq_left hn]
  change 1 + n = n + 1
  omega

/-- On a valid chain without collisions, every output of block `m`'s
coinbase whose scriptPubKey is spendable is in the coin set before every
block `n` with `m < n ≤ m + coinbaseMaturity`: no block in between can spend
it, since a coinbase output is not mature there, and no block in between
can remove it by an overwrite. -/
theorem ValidChain.coinbase_creates_mem_of_le_maturity
    (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {m n : Nat}
    (hmn : m < n) (hn : n ≤ blocks.length) (hyoung : n ≤ m + coinbaseMaturity)
    {earlier : Tx} (hearlier : earlier ∈ (blocks[m]'(by omega)).txs.val.head?)
    {o : OutPoint} {output : TxOut} (hcreates : (o, output) ∈ earlier.body.creates)
    (hspendable : output.scriptPubKey.isUnspendable = false) :
    o ∈ ((ChainState.genesis params).successors (blocks.take n)).utxos := by
  have hm : m < blocks.length := by omega
  have hconm := h.2.getElem m hm
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hearlier
  have hstateless := (Block.statelessChecks_iff _ _ _).mp
    ((blockStatelessRule_check_iff _ _ _).mp
      (((blockStatelessRule _).check_iff _).mpr hconm.stateless))
  obtain ⟨-, -, ⟨coinbase, rest', htxs, hwf, -⟩, -⟩ := hstateless
  rw [hrest] at htxs
  obtain ⟨rfl, -⟩ := List.cons.inj htxs
  have hcb : earlier.Coinbase := hwf.coinbase
  have hlen := outputs_length_le_million hwf.strippedSizeLeMaxStrippedTransactionSize
  have hnull : o ≠ OutPoint.null := ne_null_of_mem_creates hcreates hlen
  have hearlierMem : earlier ∈ blocks.flatMap fun b => b.txs.val :=
    List.mem_flatMap.mpr ⟨_, List.getElem_mem hm, by rw [hrest]; exact List.mem_cons_self⟩
  have hcreatesCoinbase : ∀ k (hk : k < blocks.length), ∀ tx ∈ blocks[k].txs.val,
      o ∈ tx.body.creates.map Prod.fst → tx.Coinbase := by
    intro k hk tx htx ho
    have htxid : earlier.txid = tx.txid :=
      (TxBody.txid_of_mem_creates (List.mem_map_of_mem (f := Prod.fst) hcreates)).symm.trans
        (TxBody.txid_of_mem_creates ho)
    have hbody := hcollision.body_eq hearlierMem
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, htx⟩) htxid
    exact (Tx.coinbase_iff_of_body_eq hbody).mp hcb
  -- The invariant holds before every block from `m + 1` up to `n`.
  have hall : ∀ k, m + 1 ≤ k → k ≤ n →
      HoldsCoinbaseFrom ((ChainState.genesis params).successors (blocks.take k)).utxos o
        (m + 1) := by
    intro k hmk
    induction k, hmk using Nat.le_induction with
    | base =>
      intro _
      have hinputs : BlockInputsValidCore _ _ blocks[m].txs.val := hconm.inputs
      rw [height_take hm.le] at hinputs
      rw [ChainState.successors_take_succ _ hm]
      change HoldsCoinbaseFrom (UtxoSet.applyTxsCore _ _ blocks[m].txs.val) o (m + 1)
      rw [height_take hm.le, ← List.take_length (l := blocks[m].txs.val)]
      refine holdsCoinbaseFrom_applyTxsCore_take le_rfl (by omega) hnull hinputs
        (hcreatesCoinbase m hm) (j := 1) ?_ _ ?_ le_rfl
      · rw [hrest]
        refine ⟨⟨output, earlier.blockProvenance (m + 1)⟩, ?_, ?_, ?_⟩
        · exact lookup_applyCore_of_spendable (by omega) hcreates hspendable
        · simp [Tx.blockProvenance, hcb]
        · simp [Tx.blockProvenance]
      · rw [hrest]
        simp
    | succ k hmk ih =>
      intro hkn
      have hk : k < blocks.length := by omega
      have hconk := h.2.getElem k hk
      have hinputs : BlockInputsValidCore _ _ blocks[k].txs.val := hconk.inputs
      rw [height_take hk.le] at hinputs
      rw [ChainState.successors_take_succ _ hk]
      change HoldsCoinbaseFrom (UtxoSet.applyTxsCore _ _ blocks[k].txs.val) o (m + 1)
      rw [height_take hk.le, ← List.take_length (l := blocks[k].txs.val)]
      exact holdsCoinbaseFrom_applyTxsCore_take (by omega) (by omega) hnull hinputs
        (hcreatesCoinbase k hk) (j := 0) (by simpa [UtxoSet.applyTxsCore] using ih (by omega))
        _ (Nat.zero_le _) le_rfl
  obtain ⟨c, hc, -⟩ := hall n (by omega) le_rfl
  exact Finmap.mem_iff.mpr ⟨c, hc⟩

/-- On a valid chain without collisions, when block `n`'s coinbase has the
txid of block `m`'s and `m < n ≤ m + coinbaseMaturity`, every outpoint that
block `n`'s coinbase creates with a spendable scriptPubKey is in the coin
set before block `n`. -/
theorem ValidChain.repeat_creates_mem_of_le_maturity
    (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {m n : Nat}
    (hmn : m < n) (hn : n < blocks.length) (hyoung : n ≤ m + coinbaseMaturity)
    {earlier coinbase : Tx} (hearlier : earlier ∈ (blocks[m]'(by omega)).txs.val.head?)
    (hcoinbase : coinbase ∈ blocks[n].txs.val.head?) (htxid : earlier.txid = coinbase.txid) :
    ∀ entry ∈ coinbase.body.creates, entry.2.scriptPubKey.isUnspendable = false →
      entry.1 ∈ ((ChainState.genesis params).successors (blocks.take n)).utxos := by
  intro entry hentry hspendable
  have hm : m < blocks.length := by omega
  obtain ⟨restm, hrestm⟩ := List.head?_eq_some_iff.mp hearlier
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hcoinbase
  have hbody := hcollision.body_eq
    (List.mem_flatMap.mpr ⟨_, List.getElem_mem hm, by rw [hrestm]; exact List.mem_cons_self⟩)
    (List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, by rw [hrest]; exact List.mem_cons_self⟩)
    htxid
  rw [← hbody] at hentry
  exact h.coinbase_creates_mem_of_le_maturity hcollision hmn hn.le hyoung hearlier hentry
    hspendable

/-- On a valid chain without collisions, the four data facts give
`PreBip34CoinbaseRepeatsUnspent` with the listed repeat pairs split in two:
`RepeatPairsUnspent` is needed only at the pairs `far`, and at the pairs
`near`, whose heights are at most `coinbaseMaturity` apart, it is replaced
by `RepeatPairsSpendable`, that every output of the earlier coinbase has a
spendable scriptPubKey. -/
theorem ValidChain.preBip34CoinbaseRepeatsUnspent_of_maturity
    (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    {far near indications : List (Nat × Nat)}
    (hrepeats : PreBip34RepeatPairs params blocks (far ++ near))
    (hunspent : RepeatPairsUnspent params blocks far)
    (hnear : ∀ a b, (a, b) ∈ near → b ≤ a + coinbaseMaturity)
    (hspendable : RepeatPairsSpendable blocks near)
    (hindications : PreBip34Indications params blocks indications)
    (hdiffer : IndicatedCoinbasesDiffer blocks indications) :
    PreBip34CoinbaseRepeatsUnspent params blocks := by
  intro m n hmn hn hlimit hlow earlier hearlier coinbase hcoinbase htxid
  by_cases hbelow : n + 1 < params.bip34Height
  · rcases List.mem_append.mp (hrepeats m n hmn hn hbelow earlier hearlier coinbase hcoinbase
      htxid) with hfar | hnearMem
    · exact hunspent m n hfar hn coinbase hcoinbase
    · intro o ho
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp ho
      have hm : m < blocks.length := by omega
      have hbody : earlier.body = coinbase.body := by
        obtain ⟨restm, hrestm⟩ := List.head?_eq_some_iff.mp hearlier
        obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hcoinbase
        exact hcollision.body_eq
          (List.mem_flatMap.mpr ⟨_, List.getElem_mem hm, by rw [hrestm]; exact List.mem_cons_self⟩)
          (List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, by rw [hrest]; exact List.mem_cons_self⟩)
          htxid
      have hout : entry.2 ∈ earlier.body.outputs.val := by
        rw [hbody]
        simp only [TxBody.creates, List.mem_map] at hentry
        obtain ⟨pair, hpair, rfl⟩ := hentry
        exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hpair)
      exact h.repeat_creates_mem_of_le_maturity hcollision hmn hn
        (by have := hnear _ _ hnearMem; omega) hearlier hcoinbase htxid entry hentry
        (hspendable m n hnearMem hm earlier hearlier entry.2 hout)
  · have hm : m < blocks.length := by omega
    have hprefix := h.coinbaseHeightPrefix_prefix_of_repeat hcollision hm hn (by omega)
      hearlier hcoinbase htxid
    have hlisted := hindications m hm hlow (n + 1) (by omega) hlimit hprefix
    exact absurd htxid (hdiffer m n hlisted hm hn earlier hearlier coinbase hcoinbase)

end Chain

/-- The listed mainnet repeats are the pair 91,722/91,880, more than
`coinbaseMaturity` blocks apart, followed by the pair 91,812/91,842, fewer
than `coinbaseMaturity` blocks apart. -/
theorem mainnetPreBip34Repeats_eq_append :
    mainnetPreBip34Repeats = [(91722, 91880)] ++ [(91812, 91842)] := rfl

/-- On a valid mainnet chain without collisions, under the mainnet data
facts with `RepeatPairsUnspent` assumed only for the pair 91,722/91,880 and,
for the pair 91,812/91,842, only that every output of block 91,812's
coinbase has a spendable scriptPubKey, no transaction after the first of
any block creates an outpoint that Core's running set holds after the
transaction's spends. -/
theorem ValidChain.coreFresh_mainnet_of_preBip34DataMaturity {pow : PowParams}
    {genesis : Block} {blocks : List Block}
    (h : ValidChain pow ChainParams.mainnet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34RepeatPairs ChainParams.mainnet blocks mainnetPreBip34Repeats)
    (hunspent : RepeatPairsUnspent ChainParams.mainnet blocks [(91722, 91880)])
    (hspendable : RepeatPairsSpendable blocks [(91812, 91842)])
    (hindications : PreBip34Indications ChainParams.mainnet blocks mainnetPreBip34Indications)
    (hdiffer : IndicatedCoinbasesDiffer blocks mainnetPreBip34Indications) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).utxos
          |>.applyTxsCore ((ChainState.genesis ChainParams.mainnet).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh_mainnet hcollision
    (h.preBip34CoinbaseRepeatsUnspent_of_maturity hcollision
      (by rw [← mainnetPreBip34Repeats_eq_append]; exact hrepeats) hunspent
      (fun a b hab => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        change 91842 ≤ 91812 + 100
        omega)
      hspendable hindications hdiffer) hn

/-- On a valid mainnet chain without collisions, under the same data facts
(`RepeatPairsUnspent` only for 91,722/91,880, and block 91,812's coinbase
outputs spendable), a block whose coinbase does not have the txid of an
earlier block's coinbase creates no outpoint that the tree's running set
holds after the creating transaction's spends. -/
theorem ValidChain.fresh_mainnet_of_preBip34DataMaturity {pow : PowParams} {genesis : Block}
    {blocks : List Block} (h : ValidChain pow ChainParams.mainnet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34RepeatPairs ChainParams.mainnet blocks mainnetPreBip34Repeats)
    (hunspent : RepeatPairsUnspent ChainParams.mainnet blocks [(91722, 91880)])
    (hspendable : RepeatPairsSpendable blocks [(91812, 91842)])
    (hindications : PreBip34Indications ChainParams.mainnet blocks mainnetPreBip34Indications)
    (hdiffer : IndicatedCoinbasesDiffer blocks mainnetPreBip34Indications) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).utxos
          |>.applyTxs ((ChainState.genesis ChainParams.mainnet).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.fresh_mainnet hcollision
    (h.preBip34CoinbaseRepeatsUnspent_of_maturity hcollision
      (by rw [← mainnetPreBip34Repeats_eq_append]; exact hrepeats) hunspent
      (fun a b hab => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        change 91842 ≤ 91812 + 100
        omega)
      hspendable hindications hdiffer) hn hfirst

end BtcLean.Consensus
