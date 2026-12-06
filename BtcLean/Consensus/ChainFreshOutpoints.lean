import BtcLean.Consensus.BlockFreshOutpoints
import BtcLean.Consensus.ValidChain
/-!
  # No overwrite of an unspent outpoint over a valid chain

  `Consensus/BlockFreshOutpoints.lean` derives fresh created outpoints for a
  block from `CreatesNoUnspent`, the BIP30 condition against the set before
  the block. Where Core enforces BIP30 that condition is a conjunct of
  `BlockConnects`. Where it does not (on the chain through `BIP34Hash`,
  from height 227,932 to 1,983,701, and at the two repeat blocks), it needs
  the chain's history. This module derives it over a valid chain, from two
  named hypotheses about the chain's transactions.

  * `NoTxidCollision`: no two transactions of the chain have serialized
    bodies that collide under double SHA-256. With it, equal txids mean
    equal bodies.
  * `PreBip34CoinbaseRepeatsUnspent`: below `bip34ImpliesBip30Limit`, a
    block whose coinbase has the txid of a coinbase below the BIP34 height
    recreates, with a spendable output, only outpoints that are unspent
    before it. Outputs with an unspendable scriptPubKey are exempt: Core's
    `AddCoin` never adds one (`src/coins.cpp:72`), so its outpoint is never
    in the set, and requiring it there would make the hypothesis false at
    every repeat of a coinbase with such an output, a repeat BIP30 does not
    reject. On mainnet the two
    such blocks are 91,842 and 91,880, and Core's comment at
    `validation.cpp:2507-2511` states that in each pair the duplicate
    coinbase overwrote the first before the first was spent. The hypothesis
    also needs that no other block below the limit repeats a coinbase below
    the BIP34 height. A chain whose block 490,897 repeated the coinbase of
    block 176,684 after it was spent, which Core accepts, does not satisfy
    the hypothesis, and the theorems say nothing about it.
    `Consensus/PreBip34CoinbaseRepeats.lean` derives this hypothesis from a
    theorem (a repeat at or above the BIP34 height forces the earlier
    coinbase to begin with the push of the later height) and four smaller
    named statements about the chain's coinbases, and says which of them
    `Tests/PreBip34Coinbases.lean` checks on the real blocks and which
    remain assumed.

  Coinbases at and above the BIP34 height and below the limit need no
  hypothesis: each begins with the push of its own height
  (`coinbaseHeight`), so two of them with the same body are at the same
  height (`eq_of_coinbaseHeightPrefix_prefix`).

  ## The argument

  The invariant `SpentStaysSpent s history` holds for the state `s` after
  the transactions `history`: every outpoint of the coin set has the txid of
  a transaction of the history, and every outpoint a non-coinbase
  transaction of the history spent is absent from the coin set and has the
  txid of a transaction of the history.

  Take a block that connects onto `s`. A non-coinbase transaction `i` of it
  whose txid is that of a transaction `t` of the history has `t`'s body, so
  it spends an outpoint `o` that `t` spent. By the invariant `o` is not in
  the set before the block, yet the input checks find it in Core's running
  view, so some transaction `k < i` of the block created it. Then `k` has
  the txid `o.txid`, which a transaction of the history has: for `k > 0`
  that contradicts the claim for `k`, by strong induction; for the coinbase
  `k = 0`, either its txid is new, or it recreates only unspent outpoints
  where its output is spendable, and `o`, being in Core's view, was created
  with a spendable output (`UtxoSet.mem_applyTxsCore_take_spendable`), so
  `o` would be in the set. Repeats inside the block go as in
  `BlockConnects.txid_ne_of_createsNoUnspent`, with the invariant in place
  of `CreatesNoUnspent`. So no non-coinbase transaction of the block repeats
  a txid of the history or of the block
  (`BlockConnects.txid_new_of_spentStaysSpent`), and then none creates an
  outpoint of the set before the block. The same facts carry the invariant
  to the state after the block (`BlockConnects.spentStaysSpent_successor`).

  The invariant fails from the limit on: there a coinbase may repeat a
  coinbase below the BIP34 height whose outputs were spent, which Core
  accepts, and then a spent outpoint returns. From the limit on, BIP30 is
  enforced, so no history argument is needed there.

  ## What is proved and what is assumed

  Over a valid chain under the two hypotheses:

  * `ValidChain.coreFresh`: no non-coinbase transaction of any block
    creates an outpoint that Core's running set holds after its spends, so
    Core's `AddCoin` never throws on it (`src/coins.cpp:80-82`). This is
    the case row 34 of `Consensus/ConnectBlock.lean` excludes.
  * `ValidChain.fresh`: every block whose coinbase does not have the txid of
    an earlier block's coinbase creates no outpoint the tree's running set
    holds after the creating transaction's spends.

  A coinbase that repeats an earlier coinbase is excluded from `fresh`, as
  it must be: the coinbases of blocks 91,842 and 91,880 do recreate unspent
  outpoints, and Core lets coinbases overwrite (`possible_overwrite =
  fCoinbase`, `src/coins.cpp:121-128`).

  Checked claims:

  * `spentStaysSpent_genesis`: the invariant holds for the genesis state and
    the empty history.
  * `BlockConnects.txid_new_of_spentStaysSpent`: in a block that connects
    onto a state satisfying the invariant, with the coinbase condition and
    without collisions, no non-coinbase transaction has the txid of a
    transaction of the history, and no two transactions have the same txid.
  * `BlockConnects.mem_of_creates_old`,
    `BlockConnects.creates_notMem_of_spentStaysSpent`: in such a block, an
    outpoint created with a spendable output and a txid of the history is
    unspent before the block, and no non-coinbase transaction creates an outpoint of the set
    before the block.
  * `BlockConnects.spentStaysSpent_successor`: the invariant passes to the
    state after the block, with the block's transactions added to the
    history.
  * `ChainState.successors_take_succ`, `ChainState.height_successors`,
    `BlocksConnect.getElem`: block `n` of blocks that connect connects onto
    the state the first `n` produce, whose next height is `n` more.
  * `ValidChain.coinbase_of_mem_history`: on a valid chain without
    collisions, an earlier transaction with the txid of a block's coinbase
    is an earlier block's coinbase.
  * `ValidChain.coinbaseNewOrOverwrites`: below the limit, every block of a
    valid chain meets the coinbase condition, by BIP34 for coinbases from
    the BIP34 height and by `PreBip34CoinbaseRepeatsUnspent` below it.
  * `ValidChain.spentStaysSpent`: below the limit, the state before every
    block satisfies the invariant.
  * `ValidChain.coreFresh`, `ValidChain.createsNoUnspent`,
    `ValidChain.fresh`: the freshness results above, and the BIP30
    condition for every block whose coinbase is not a repeat, for
    parameters whose limit is at most `2 ^ 31`.
  * `ValidChain.coreFresh_mainnet`, `ValidChain.fresh_mainnet`: the same on
    mainnet.
  * `preBip34CoinbaseRepeatsUnspent_of_bip34Height_le_one`: when the BIP34
    height is at most 1, as on testnet4, signet and regtest,
    `PreBip34CoinbaseRepeatsUnspent` holds for every list of blocks.
  * `ValidChain.coreFresh_of_bip34Height_le_one`,
    `ValidChain.createsNoUnspent_of_bip34Height_le_one`,
    `ValidChain.fresh_of_bip34Height_le_one`: the freshness results for
    such parameters without the repeat hypothesis: `coreFresh` under
    `NoTxidCollision` alone, the other two also needing the block's
    coinbase to repeat no earlier coinbase.
    `Networks/ValidChain.lean` states them for testnet4, signet and
    regtest.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-! ## The history invariant -/

/-- After the transactions `history`, every outpoint of the state's coin set
has the txid of a transaction of the history, and every outpoint a
non-coinbase transaction of the history spent is not in the coin set and has
the txid of a transaction of the history. -/
def SpentStaysSpent (s : ChainState) (history : List Tx) : Prop :=
  (∀ o ∈ s.utxos, ∃ t ∈ history, t.txid = o.txid) ∧
    ∀ t ∈ history, ¬ t.Coinbase → ∀ o ∈ t.body.spends,
      o ∉ s.utxos ∧ ∃ v ∈ history, v.txid = o.txid

/-- The genesis state and the empty history satisfy the invariant: the coin
set is empty. -/
theorem spentStaysSpent_genesis (params : ChainParams) :
    SpentStaysSpent (ChainState.genesis params) [] :=
  ⟨fun o ho => absurd ho (Finmap.notMem_empty (a := o)), fun _ ht => absurd ht List.not_mem_nil⟩

/-- The coinbase condition for a block onto a state after `history`: the
coinbase has a txid no transaction of the history has, or every outpoint it
creates with a spendable scriptPubKey is in the state's coin set. -/
def CoinbaseNewOrOverwrites (s : ChainState) (history : List Tx) (b : Block) : Prop :=
  ∀ coinbase ∈ b.txs.val.head?, (∀ t ∈ history, t.txid ≠ coinbase.txid) ∨
    ∀ entry ∈ coinbase.body.creates, entry.2.scriptPubKey.isUnspendable = false →
      entry.1 ∈ s.utxos

/-- The first transaction of a nonempty list is its head. -/
private theorem getElem_zero_mem_head? {txs : List Tx} (h : 0 < txs.length) :
    txs[0] ∈ txs.head? := by
  cases txs with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons tx txs => rfl

/-! ## One block -/

section Block

variable {pow : PowParams} {params : ChainParams} {s : ChainState} {b : Block}
  {history : List Tx}

/-- In a block that connects onto a state satisfying the invariant for
`history`, with the coinbase condition and no collision among the history
and the block, no transaction after the first has the txid of a transaction
of the history, and no two transactions of the block have the same txid. -/
theorem BlockConnects.txid_new_of_spentStaysSpent (h : BlockConnects pow params s b)
    (hinv : SpentStaysSpent s history) (hcoinbase : CoinbaseNewOrOverwrites s history b)
    (hcollision : NoTxidCollision (history ++ b.txs.val)) :
    ∀ i (hi : i < b.txs.val.length),
      (0 < i → ∀ t ∈ history, t.txid ≠ b.txs.val[i].txid) ∧
        ∀ j (hj : j < i), (b.txs.val[j]'(by omega)).txid ≠ b.txs.val[i].txid := by
  have hinputs : BlockInputsValidCore s.utxos s.height b.txs.val := h.inputs
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    -- An outpoint created with a spendable output by an earlier transaction
    -- `k` whose txid the history has is in the coin set before the block.
    have hold : ∀ k (hk : k < b.txs.val.length), k < i →
        ∀ entry ∈ b.txs.val[k].body.creates, entry.2.scriptPubKey.isUnspendable = false →
          (∃ t ∈ history, t.txid = entry.1.txid) → entry.1 ∈ s.utxos := by
      intro k hk hki entry hentry hspendable ⟨t, ht, htxid⟩
      have ho := List.mem_map_of_mem (f := Prod.fst) hentry
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rcases hcoinbase _ (getElem_zero_mem_head? hk) with hfresh | hover
        · exact absurd (htxid.trans (TxBody.txid_of_mem_creates ho)) (hfresh t ht)
        · exact hover entry hentry hspendable
      · exact absurd (htxid.trans (TxBody.txid_of_mem_creates ho)) ((ih k hki hk).1 hpos t ht)
    have hwf_of_pos : 0 < i → b.txs.val[i].WellFormed := h.wellFormed_of_pos hi
    refine ⟨fun hpos t ht htxid => ?_, fun j hji htxid => ?_⟩
    · have hwf := hwf_of_pos hpos
      have hbody := hcollision.body_eq (List.mem_append_left _ ht)
        (List.mem_append_right _ (List.getElem_mem hi)) htxid
      have hcbt : ¬ t.Coinbase := (Tx.coinbase_iff_of_body_eq hbody).not.mpr hwf.not_coinbase
      obtain ⟨input, hinput⟩ := List.exists_mem_of_ne_nil _ hwf.inputsNonempty
      have hspends : input.prevout ∈ b.txs.val[i].body.spends := List.mem_map_of_mem hinput
      obtain ⟨hgone, hcreator⟩ := hinv.2 t ht hcbt _ (by rw [hbody]; exact hspends)
      have hat := (hinputs i hi hwf.not_coinbase).spends_mem _ hspends
      rcases UtxoSet.mem_applyTxsCore_take_spendable hi.le hat with
        hpre | ⟨k, hk, hki, out, hcreates, hspendable⟩
      · exact hgone hpre
      · exact hgone (hold k hk hki _ hcreates hspendable hcreator)
    · have hwf := hwf_of_pos (by omega)
      have hbody := hcollision.body_eq (List.mem_append_right _ (List.getElem_mem _))
        (List.mem_append_right _ (List.getElem_mem hi)) htxid
      have hcbj : ¬ (b.txs.val[j]'(by omega)).Coinbase :=
        (Tx.coinbase_iff_of_body_eq hbody).not.mpr hwf.not_coinbase
      have hjpos : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact absurd (h.coinbase_zero (by omega)) hcbj
        · exact hpos
      obtain ⟨input, hinput⟩ := List.exists_mem_of_ne_nil _ hwf.inputsNonempty
      have hspends : input.prevout ∈ b.txs.val[i].body.spends := List.mem_map_of_mem hinput
      have hspendsj : input.prevout ∈ (b.txs.val[j]'(by omega)).body.spends := by
        rw [hbody]
        exact hspends
      have hat_i := (hinputs i hi hwf.not_coinbase).spends_mem _ hspends
      have hat_j := (hinputs j (by omega) hcbj).spends_mem _ hspendsj
      obtain ⟨k, hk, hjk, hki, hcreates⟩ :=
        UtxoSet.mem_applyTxsCore_take_of_mem_spends (by omega) hspendsj hji hi.le hat_i
      have hktxid := TxBody.txid_of_mem_creates hcreates
      rcases UtxoSet.mem_applyTxsCore_take (by omega) hat_j with hpre | ⟨v, hv, hvj, hcreatesv⟩
      · obtain ⟨t, ht, htxid'⟩ := hinv.1 _ hpre
        exact (ih k hki hk).1 (by omega) t ht (htxid'.trans hktxid)
      · exact (ih k hki hk).2 v (by omega)
          ((TxBody.txid_of_mem_creates hcreatesv).symm.trans hktxid)

/-- In a block that connects onto a state satisfying the invariant, with the
coinbase condition and no collision, an outpoint created with a spendable
output by a transaction of the block whose txid the history has is in the
coin set before the block. -/
theorem BlockConnects.mem_of_creates_old (h : BlockConnects pow params s b)
    (hinv : SpentStaysSpent s history) (hcoinbase : CoinbaseNewOrOverwrites s history b)
    (hcollision : NoTxidCollision (history ++ b.txs.val)) {k : Nat}
    (hk : k < b.txs.val.length) {o : OutPoint} {out : TxOut}
    (hcreates : (o, out) ∈ b.txs.val[k].body.creates)
    (hspendable : out.scriptPubKey.isUnspendable = false)
    (hold : ∃ t ∈ history, t.txid = o.txid) : o ∈ s.utxos := by
  obtain ⟨t, ht, htxid⟩ := hold
  have ho := List.mem_map_of_mem (f := Prod.fst) hcreates
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rcases hcoinbase _ (getElem_zero_mem_head? hk) with hfresh | hover
    · exact absurd (htxid.trans (TxBody.txid_of_mem_creates ho)) (hfresh t ht)
    · exact hover _ hcreates hspendable
  · exact absurd (htxid.trans (TxBody.txid_of_mem_creates ho))
      ((h.txid_new_of_spentStaysSpent hinv hcoinbase hcollision k hk).1 hpos t ht)

/-- In a block that connects onto a state satisfying the invariant, with the
coinbase condition and no collision, no transaction after the first creates
an outpoint of the coin set before the block. -/
theorem BlockConnects.creates_notMem_of_spentStaysSpent (h : BlockConnects pow params s b)
    (hinv : SpentStaysSpent s history) (hcoinbase : CoinbaseNewOrOverwrites s history b)
    (hcollision : NoTxidCollision (history ++ b.txs.val)) {i : Nat}
    (hi : i < b.txs.val.length) (hpos : 0 < i) :
    ∀ o ∈ b.txs.val[i].body.creates.map Prod.fst, o ∉ s.utxos := by
  intro o ho hmem
  obtain ⟨t, ht, htxid⟩ := hinv.1 o hmem
  exact (h.txid_new_of_spentStaysSpent hinv hcoinbase hcollision i hi).1 hpos t ht
    (htxid.trans (TxBody.txid_of_mem_creates ho))

/-- A block that connects onto a state satisfying the invariant, with the
coinbase condition and no collision, gives a successor state satisfying the
invariant for the history followed by the block's transactions. -/
theorem BlockConnects.spentStaysSpent_successor (h : BlockConnects pow params s b)
    (hinv : SpentStaysSpent s history) (hcoinbase : CoinbaseNewOrOverwrites s history b)
    (hcollision : NoTxidCollision (history ++ b.txs.val)) :
    SpentStaysSpent (s.successor b) (history ++ b.txs.val) := by
  have hinputs : BlockInputsValidCore s.utxos s.height b.txs.val := h.inputs
  have hnew := h.txid_new_of_spentStaysSpent hinv hcoinbase hcollision
  have hafter : ∀ {o : OutPoint}, o ∈ (s.successor b).utxos →
      o ∈ s.utxos ∨ ∃ v, ∃ hv : v < b.txs.val.length, v < b.txs.val.length ∧
        ∃ out, (o, out) ∈ b.txs.val[v].body.creates ∧
          out.scriptPubKey.isUnspendable = false := fun {o} ho =>
    UtxoSet.mem_applyTxsCore_take_spendable (m := b.txs.val.length) le_rfl
      (by rw [List.take_length]; exact ho)
  refine ⟨fun o ho => ?_, fun t ht hcb o ho => ?_⟩
  · rcases hafter ho with hpre | ⟨v, hv, -, out, hcreates, -⟩
    · obtain ⟨t, ht, htxid⟩ := hinv.1 o hpre
      exact ⟨t, List.mem_append_left _ ht, htxid⟩
    · exact ⟨_, List.mem_append_right _ (List.getElem_mem hv),
        (TxBody.txid_of_mem_creates (List.mem_map_of_mem (f := Prod.fst) hcreates)).symm⟩
  · rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨hgone, v, hv, hvtxid⟩ := hinv.2 t ht hcb o ho
      refine ⟨fun hmem => ?_, v, List.mem_append_left _ hv, hvtxid⟩
      rcases hafter hmem with hpre | ⟨k, hk, -, out, hcreates, hspendable⟩
      · exact hgone hpre
      · exact hgone (h.mem_of_creates_old hinv hcoinbase hcollision hk hcreates hspendable
          ⟨v, hv, hvtxid⟩)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      have hjpos : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact absurd (h.coinbase_zero hj) hcb
        · exact hpos
      have hat := (hinputs j hj hcb).spends_mem o ho
      refine ⟨fun hmem => ?_, ?_⟩
      · obtain ⟨k, hk, hjk, -, hcreates⟩ :=
          UtxoSet.mem_applyTxsCore_take_of_mem_spends hj ho hj le_rfl
            (by rw [List.take_length]; exact hmem)
        have hktxid := TxBody.txid_of_mem_creates hcreates
        rcases UtxoSet.mem_applyTxsCore_take hj.le hat with hpre | ⟨v, hv, hvj, hcreatesv⟩
        · obtain ⟨t, ht, htxid⟩ := hinv.1 _ hpre
          exact (hnew k hk).1 (by omega) t ht (htxid.trans hktxid)
        · exact (hnew k hk).2 v (by omega)
            ((TxBody.txid_of_mem_creates hcreatesv).symm.trans hktxid)
      · rcases UtxoSet.mem_applyTxsCore_take hj.le hat with hpre | ⟨v, hv, -, hcreatesv⟩
        · obtain ⟨t, ht, htxid⟩ := hinv.1 _ hpre
          exact ⟨t, List.mem_append_left _ ht, htxid⟩
        · exact ⟨_, List.mem_append_right _ (List.getElem_mem hv),
            (TxBody.txid_of_mem_creates hcreatesv).symm⟩

end Block

/-! ## A valid chain -/

/-- The state after the first `n + 1` blocks of a list is the successor of
the state after the first `n` by block `n`. -/
theorem ChainState.successors_take_succ (s : ChainState) {blocks : List Block} {n : Nat}
    (hn : n < blocks.length) :
    s.successors (blocks.take (n + 1)) = (s.successors (blocks.take n)).successor blocks[n] := by
  rw [List.take_succ_eq_append_getElem hn, ChainState.successors, ChainState.successors,
    List.foldl_append]
  rfl

/-- After a list of blocks, the state's next height is the old one plus the
number of blocks. -/
theorem ChainState.height_successors (s : ChainState) (blocks : List Block) :
    (s.successors blocks).height = s.height + blocks.length := by
  unfold ChainState.height
  rw [ChainState.headers_successors]
  simp only [List.length_append, List.length_reverse, List.length_map]
  omega

/-- When a list of blocks connects onto `s`, block `n` connects onto the
state the first `n` blocks produce. -/
theorem BlocksConnect.getElem {pow : PowParams} {params : ChainParams} :
    ∀ {s : ChainState} {blocks : List Block}, BlocksConnect pow params s blocks →
      ∀ n (hn : n < blocks.length),
        BlockConnects pow params (s.successors (blocks.take n)) blocks[n]
  | _, [], _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _, _ :: _, ⟨hb, _⟩, 0, _ => hb
  | _, _ :: _, ⟨_, hrest⟩, n + 1, hn => BlocksConnect.getElem hrest n (by simpa using hn)

/-- Below `bip34ImpliesBip30Limit`, a block whose coinbase has the txid of
the coinbase of a block below the BIP34 height creates, with a spendable
scriptPubKey, only outpoints that are in the coin set before it. Block `n`
of `blocks` is at height `n + 1`; the genesis block, at height 0, is not in
the list. -/
def PreBip34CoinbaseRepeatsUnspent (params : ChainParams) (blocks : List Block) : Prop :=
  ∀ m n (hmn : m < n) (hn : n < blocks.length), n + 1 < params.bip34ImpliesBip30Limit →
    m + 1 < params.bip34Height →
    ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?, ∀ coinbase ∈ blocks[n].txs.val.head?,
      earlier.txid = coinbase.txid →
        ∀ entry ∈ coinbase.body.creates, entry.2.scriptPubKey.isUnspendable = false →
          entry.1 ∈ ((ChainState.genesis params).successors (blocks.take n)).utxos

section Chain

variable {pow : PowParams} {params : ChainParams} {genesis : Block} {blocks : List Block}

/-- The state before block `n` of a chain has next height `n + 1`. -/
private theorem height_take {n : Nat} (hn : n ≤ blocks.length) :
    ((ChainState.genesis params).successors (blocks.take n)).height = n + 1 := by
  rw [ChainState.height_successors, List.length_take, Nat.min_eq_left hn]
  change 1 + n = n + 1
  omega

/-- The transactions of the first `n + 1` blocks are those of the first `n`
followed by those of block `n`. -/
private theorem flatMap_take_succ {n : Nat} (hn : n < blocks.length) :
    (blocks.take (n + 1)).flatMap (fun b => b.txs.val)
      = (blocks.take n).flatMap (fun b => b.txs.val) ++ blocks[n].txs.val := by
  rw [List.take_succ_eq_append_getElem hn, List.flatMap_append]
  simp

/-- No collision among the chain's transactions gives none among the
transactions up to and including block `n`. -/
private theorem noTxidCollision_take {n : Nat} (hn : n < blocks.length)
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) :
    NoTxidCollision ((blocks.take n).flatMap (fun b => b.txs.val) ++ blocks[n].txs.val) := by
  rw [← flatMap_take_succ hn]
  refine hcollision.mono fun t ht => ?_
  obtain ⟨b, hb, htb⟩ := List.mem_flatMap.mp ht
  exact List.mem_flatMap.mpr ⟨b, List.take_subset _ _ hb, htb⟩

/-- At or above `bip34ImpliesBip30Limit`, BIP30 is enforced for block `n`. -/
private theorem bip30Enforced_of_limit {n : Nat} (hn : n < blocks.length)
    (hlt : ¬ n + 1 < params.bip34ImpliesBip30Limit) :
    params.Bip30Enforced
      ((ChainState.genesis params).successors (blocks.take n)).headers blocks[n].header := by
  refine Or.inr ?_
  have := height_take (params := params) hn.le
  unfold ChainState.height at this
  omega

/-- On a valid chain without collisions, a transaction of the blocks before
block `n` with the txid of block `n`'s coinbase is the coinbase of an
earlier block. -/
theorem ValidChain.coinbase_of_mem_history (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length) {coinbase : Tx} (hcoinbase : coinbase ∈ blocks[n].txs.val.head?)
    {t : Tx} (ht : t ∈ (blocks.take n).flatMap fun b => b.txs.val)
    (htxid : t.txid = coinbase.txid) :
    ∃ m, ∃ hm : m < n, t ∈ (blocks[m]'(by omega)).txs.val.head? := by
  obtain ⟨b', hb', htb'⟩ := List.mem_flatMap.mp ht
  obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.mp hb'
  have hmn : m < n := by omega
  have hml : m < blocks.length := by omega
  have hconnects := h.2.getElem n hn
  have hconnectsm := h.2.getElem m hml
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hcoinbase
  have hcb : coinbase.Coinbase := by
    have := hconnects.coinbase_zero (by rw [hrest]; simp)
    simpa [hrest] using this
  have hbody := hcollision.body_eq
    (List.mem_flatMap.mpr ⟨_, List.take_subset _ _ hb', htb'⟩)
    (List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, by rw [hrest]; exact List.mem_cons_self⟩)
    htxid
  have hcbt : t.Coinbase := (Tx.coinbase_iff_of_body_eq hbody).mpr hcb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htb'
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact ⟨m, hmn, getElem_zero_mem_head? hk⟩
  · exact absurd hcbt (hconnectsm.wellFormed_of_pos hk hpos).not_coinbase

/-- On a valid chain without collisions, under `PreBip34CoinbaseRepeatsUnspent`,
every block below `bip34ImpliesBip30Limit` meets the coinbase condition: its
coinbase's txid is new, or every outpoint it creates with a spendable
scriptPubKey is unspent before it. -/
theorem ValidChain.coinbaseNewOrOverwrites (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hlimit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31)
    (hrepeats : PreBip34CoinbaseRepeatsUnspent params blocks) {n : Nat}
    (hn : n < blocks.length) (hheight : n + 1 < params.bip34ImpliesBip30Limit) :
    CoinbaseNewOrOverwrites ((ChainState.genesis params).successors (blocks.take n))
      ((blocks.take n).flatMap fun b => b.txs.val) blocks[n] := by
  intro coinbase hcoinbase
  by_cases hex : ∃ t ∈ (blocks.take n).flatMap (fun b => b.txs.val), t.txid = coinbase.txid
  · right
    obtain ⟨t, ht, htxid⟩ := hex
    obtain ⟨m, hmn, htm⟩ := h.coinbase_of_mem_history hcollision hn hcoinbase ht htxid
    by_cases hlow : m + 1 < params.bip34Height
    · exact hrepeats m n hmn hn hheight hlow t htm coinbase hcoinbase htxid
    · exfalso
      have hml : m < blocks.length := by omega
      obtain ⟨restm, hrestm⟩ := List.head?_eq_some_iff.mp htm
      obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hcoinbase
      have hbody := hcollision.body_eq
        (List.mem_flatMap.mpr ⟨_, List.getElem_mem hml, by rw [hrestm]; exact List.mem_cons_self⟩)
        (List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, by rw [hrest]; exact List.mem_cons_self⟩)
        htxid
      have hscript : (blocks[m]'hml).firstScriptSig = blocks[n].firstScriptSig := by
        simp [Block.firstScriptSig, hrestm, hrest, hbody]
      have hprefixm := (coinbaseHeightRule_holds_iff params _
        (by rw [height_take hml.le]; omega)).mp (h.2.getElem m hml).coinbaseHeight
      have hprefixn := (coinbaseHeightRule_holds_iff params _
        (by rw [height_take hn.le]; omega)).mp (h.2.getElem n hn).coinbaseHeight
      rw [height_take hml.le, hscript] at hprefixm
      rw [height_take hn.le] at hprefixn
      have := eq_of_coinbaseHeightPrefix_prefix (by omega) (by omega) hprefixm hprefixn
      omega
  · left
    push Not at hex
    exact fun t ht htxid => hex t ht htxid

/-- On a valid chain without collisions, under `PreBip34CoinbaseRepeatsUnspent`,
the state before every block below `bip34ImpliesBip30Limit` satisfies the
invariant for the transactions of the blocks before it. -/
theorem ValidChain.spentStaysSpent (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hlimit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31)
    (hrepeats : PreBip34CoinbaseRepeatsUnspent params blocks) :
    ∀ n, n ≤ blocks.length → n < params.bip34ImpliesBip30Limit →
      SpentStaysSpent ((ChainState.genesis params).successors (blocks.take n))
        ((blocks.take n).flatMap fun b => b.txs.val)
  | 0, _, _ => spentStaysSpent_genesis params
  | n + 1, hn, hlt => by
    have hn' : n < blocks.length := by omega
    have hinv := ValidChain.spentStaysSpent h hcollision hlimit hrepeats n (by omega) (by omega)
    have hstep := (h.2.getElem n hn').spentStaysSpent_successor hinv
      (h.coinbaseNewOrOverwrites hcollision hlimit hrepeats hn' hlt)
      (noTxidCollision_take hn' hcollision)
    rw [ChainState.successors_take_succ _ hn', flatMap_take_succ hn']
    exact hstep

/-- On a valid chain without collisions, under `PreBip34CoinbaseRepeatsUnspent`,
no transaction after the first of any block creates an outpoint that Core's
running set holds after the transaction's spends. -/
theorem ValidChain.coreFresh (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hlimit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31)
    (hrepeats : PreBip34CoinbaseRepeatsUnspent params blocks) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis params).successors (blocks.take n)).utxos.applyTxsCore
          ((ChainState.genesis params).successors (blocks.take n)).height
          (blocks[n].txs.val.take i)).spend blocks[n].txs.val[i].body.spends) := by
  have hconnects := h.2.getElem n hn
  have hblock : NoTxidCollision blocks[n].txs.val :=
    hcollision.mono fun _ ht => List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, ht⟩
  by_cases hlt : n + 1 < params.bip34ImpliesBip30Limit
  · intro i hi hpos o ho hmem
    have hinv := h.spentStaysSpent hcollision hlimit hrepeats n hn.le (by omega)
    have hcoinbase := h.coinbaseNewOrOverwrites hcollision hlimit hrepeats hn hlt
    have hcollision' := noTxidCollision_take hn hcollision
    rcases UtxoSet.mem_applyTxsCore_take hi.le (UtxoSet.mem_spend.mp hmem).1 with
      hpre | ⟨v, hv, hvi, hcreates⟩
    · exact hconnects.creates_notMem_of_spentStaysSpent hinv hcoinbase hcollision' hi hpos o ho
        hpre
    · exact (hconnects.txid_new_of_spentStaysSpent hinv hcoinbase hcollision' i hi).2 v hvi
        ((TxBody.txid_of_mem_creates hcreates).symm.trans (TxBody.txid_of_mem_creates ho))
  · intro i hi _
    exact hconnects.coreFresh_of_createsNoUnspent
      (hconnects.bip30 (bip30Enforced_of_limit hn hlt)) hblock i hi

/-- On a valid chain without collisions, under `PreBip34CoinbaseRepeatsUnspent`,
a block whose coinbase does not have the txid of an earlier block's coinbase
has no output keyed by an outpoint of the coin set before it. -/
theorem ValidChain.createsNoUnspent (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hlimit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31)
    (hrepeats : PreBip34CoinbaseRepeatsUnspent params blocks) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    CreatesNoUnspent ((ChainState.genesis params).successors (blocks.take n)).utxos
      blocks[n].txs.val := by
  have hconnects := h.2.getElem n hn
  by_cases hlt : n + 1 < params.bip34ImpliesBip30Limit
  · intro tx htx o ho hmem
    have hinv := h.spentStaysSpent hcollision hlimit hrepeats n hn.le (by omega)
    have hcoinbase := h.coinbaseNewOrOverwrites hcollision hlimit hrepeats hn hlt
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htx
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · obtain ⟨t, ht, htxid⟩ := hinv.1 o hmem
      have htxid' := htxid.trans (TxBody.txid_of_mem_creates ho)
      obtain ⟨m, hm, htm⟩ := h.coinbase_of_mem_history hcollision hn
        (getElem_zero_mem_head? hi) ht htxid'
      exact hfirst m hm t htm _ (getElem_zero_mem_head? hi) htxid'
    · exact hconnects.creates_notMem_of_spentStaysSpent hinv hcoinbase
        (noTxidCollision_take hn hcollision) hi hpos o ho hmem
  · exact hconnects.bip30 (bip30Enforced_of_limit hn hlt)

/-- On a valid chain without collisions, under `PreBip34CoinbaseRepeatsUnspent`,
a block whose coinbase does not have the txid of an earlier block's coinbase
creates no outpoint that the tree's running set holds after the creating
transaction's spends. -/
theorem ValidChain.fresh (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hlimit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31)
    (hrepeats : PreBip34CoinbaseRepeatsUnspent params blocks) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis params).successors (blocks.take n)).utxos.applyTxs
          ((ChainState.genesis params).successors (blocks.take n)).height
          (blocks[n].txs.val.take i)).spend blocks[n].txs.val[i].body.spends) :=
  (h.2.getElem n hn).fresh_of_createsNoUnspent
    (h.createsNoUnspent hcollision hlimit hrepeats hn hfirst)
    (hcollision.mono fun _ ht => List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, ht⟩)

end Chain

/-! ## Parameters with BIP34 from height 1 -/

/-- When the BIP34 height is at most 1, `PreBip34CoinbaseRepeatsUnspent`
holds for every list of blocks: block `m` of the list is at height `m + 1`,
which is never below the BIP34 height, so the hypothesis has no case. -/
theorem preBip34CoinbaseRepeatsUnspent_of_bip34Height_le_one {params : ChainParams}
    (hbip34 : params.bip34Height ≤ 1) (blocks : List Block) :
    PreBip34CoinbaseRepeatsUnspent params blocks :=
  fun _ _ _ _ _ hlow => absurd hlow (by omega)

section Bip34FromOne

variable {pow : PowParams} {params : ChainParams} {genesis : Block} {blocks : List Block}

/-- On a valid chain without collisions, under parameters whose BIP34
height is at most 1 and whose `bip34ImpliesBip30Limit` is at most `2 ^ 31`,
no transaction after the first of any block creates an outpoint that Core's
running set holds after the transaction's spends. -/
theorem ValidChain.coreFresh_of_bip34Height_le_one
    (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hlimit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31) (hbip34 : params.bip34Height ≤ 1)
    {n : Nat} (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis params).successors (blocks.take n)).utxos.applyTxsCore
          ((ChainState.genesis params).successors (blocks.take n)).height
          (blocks[n].txs.val.take i)).spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh hcollision hlimit (preBip34CoinbaseRepeatsUnspent_of_bip34Height_le_one hbip34 _) hn

/-- On a valid chain without collisions, under parameters whose BIP34
height is at most 1 and whose `bip34ImpliesBip30Limit` is at most `2 ^ 31`,
a block whose coinbase does not have the txid of an earlier block's coinbase
has no output keyed by an outpoint of the coin set before it. -/
theorem ValidChain.createsNoUnspent_of_bip34Height_le_one
    (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hlimit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31) (hbip34 : params.bip34Height ≤ 1)
    {n : Nat} (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    CreatesNoUnspent ((ChainState.genesis params).successors (blocks.take n)).utxos
      blocks[n].txs.val :=
  h.createsNoUnspent hcollision hlimit
    (preBip34CoinbaseRepeatsUnspent_of_bip34Height_le_one hbip34 _) hn hfirst

/-- On a valid chain without collisions, under parameters whose BIP34
height is at most 1 and whose `bip34ImpliesBip30Limit` is at most `2 ^ 31`,
a block whose coinbase does not have the txid of an earlier block's coinbase
creates no outpoint that the tree's running set holds after the creating
transaction's spends. -/
theorem ValidChain.fresh_of_bip34Height_le_one
    (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hlimit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31) (hbip34 : params.bip34Height ≤ 1)
    {n : Nat} (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis params).successors (blocks.take n)).utxos.applyTxs
          ((ChainState.genesis params).successors (blocks.take n)).height
          (blocks[n].txs.val.take i)).spend blocks[n].txs.val[i].body.spends) :=
  h.fresh hcollision hlimit (preBip34CoinbaseRepeatsUnspent_of_bip34Height_le_one hbip34 _) hn
    hfirst

end Bip34FromOne

/-- On mainnet, the limit `bip34ImpliesBip30Limit` is at most `2 ^ 31`. -/
theorem ChainParams.mainnet_bip34ImpliesBip30Limit_le :
    ChainParams.mainnet.bip34ImpliesBip30Limit ≤ 2 ^ 31 := by
  change 1983702 ≤ 2 ^ 31
  norm_num

/-- On a valid mainnet chain without collisions, under
`PreBip34CoinbaseRepeatsUnspent`, no transaction after the first of any
block creates an outpoint that Core's running set holds after the
transaction's spends. -/
theorem ValidChain.coreFresh_mainnet {pow : PowParams} {genesis : Block} {blocks : List Block}
    (h : ValidChain pow ChainParams.mainnet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34CoinbaseRepeatsUnspent ChainParams.mainnet blocks) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).utxos
          |>.applyTxsCore ((ChainState.genesis ChainParams.mainnet).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh hcollision ChainParams.mainnet_bip34ImpliesBip30Limit_le hrepeats hn

/-- On a valid mainnet chain without collisions, under
`PreBip34CoinbaseRepeatsUnspent`, a block whose coinbase does not have the
txid of an earlier block's coinbase creates no outpoint that the tree's
running set holds after the creating transaction's spends. -/
theorem ValidChain.fresh_mainnet {pow : PowParams} {genesis : Block} {blocks : List Block}
    (h : ValidChain pow ChainParams.mainnet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34CoinbaseRepeatsUnspent ChainParams.mainnet blocks) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).utxos
          |>.applyTxs ((ChainState.genesis ChainParams.mainnet).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.fresh hcollision ChainParams.mainnet_bip34ImpliesBip30Limit_le hrepeats hn hfirst

end BtcLean.Consensus
