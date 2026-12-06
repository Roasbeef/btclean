import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Consensus.ChainParams
import BtcLean.Consensus.TxContextual
import BtcLean.Consensus.Rule
import BtcLean.Consensus.Ancestor
/-!
  # BIP30: no transaction overwrites an unspent output

  Bitcoin Core v28.0's `ConnectBlock` (`src/validation.cpp:2505-2577`)
  decides once per block whether to check BIP30, and when it does, fails
  with `bad-txns-BIP30` if any output of any transaction of the block,
  coinbase included, is keyed by an outpoint the coins view holds before
  the block is applied:

  ```
  fEnforceBIP30 = !IsBIP30Repeat(*pindex);
  pindexBIP34height = pindex->pprev->GetAncestor(BIP34Height);
  fEnforceBIP30 = fEnforceBIP30 &&
    (!pindexBIP34height || !(pindexBIP34height->GetBlockHash() == BIP34Hash));
  if (fEnforceBIP30 || pindex->nHeight >= BIP34_IMPLIES_BIP30_LIMIT) {
    for each tx in block.vtx, for each output index o:
      if (view.HaveCoin(COutPoint(tx->GetHash(), o))) -> "bad-txns-BIP30"
  }
  ```

  `IsBIP30Repeat` (`validation.cpp:6304-6308`) holds for the two blocks at
  heights 91,842 and 91,880 with their hashes, `ChainParams.bip30Repeats`.
  The loop runs before any transaction of the block is applied, so the view
  is the set before the block. The previous headers are an input, tip-first,
  so the block's height is their number (the genesis header is the last
  one); `GetAncestor(BIP34Height)` of the parent is the header at that
  height, or none when the parent is lower. The lookup is the one the other
  rules use, `ancestorHeaders` (`Consensus/Ancestor.lean`), whose head is
  the ancestor; since `ancestorHeaders` is total and returns the whole list
  for a height at or above the block's, the schedule first tests that the
  BIP34 height is below the block's height, which is when Core's
  `GetAncestor` finds a block.

  ## How it relates to `creates_do_not_overwrite`

  `Tx.Admissible.creates_do_not_overwrite` (`Consensus/TxContextual.lean`)
  is a different rule, and it is left unchanged: it applies to
  non-coinbase transactions only, against the running set (after the
  transactions before it in the block), at every height, with no exception.
  The two agree in one direction only.

  * The block rule, where enforced, and pairwise distinct txids in the block
    give `creates_do_not_overwrite` for every transaction, coinbase included
    (`createsNoUnspent_running_of_createsNoUnspent`). Without distinct txids
    two transactions of one block could create the same outpoint; that needs
    equal bodies or a double-SHA-256 collision (`Tx.txid_binding`).
  * The converse fails. The per-transaction rule says nothing about the
    coinbase, so a coinbase recreating an unspent output passes it and fails
    the block rule (`not_createsNoUnspent_of_mem`). And because the
    per-transaction rule reads the running set, a transaction may spend an
    unspent output that a later transaction of the same block recreates: the
    running set no longer holds it, the set before the block does
    (`spend_then_recreate`).
  * Where Core does not enforce BIP30 (the two repeat blocks, and on the
    chain through `BIP34Hash` below 1,983,702), the block rule holds for
    every block (`bip30Rule_holds_of_not_enforced`), while the
    per-transaction rule still rejects a non-coinbase overwrite.

  ## Overwrites where BIP30 is not checked

  Where BIP30 is not checked, Core's `UpdateCoins` calls `AddCoins` with
  `check_for_overwrite = false`, so `AddCoin` gets
  `possible_overwrite = fCoinbase` (`src/coins.cpp:121-128`). For a
  non-coinbase transaction recreating an unspent outpoint, `AddCoin` throws
  `std::logic_error` (`coins.cpp:80-82`): Core does not reject the block, it
  stops. The Lean fold `UtxoSet.applyTxs` replaces the coin instead
  (`Finmap.insert`). The case is unreachable as long as txids do not repeat:
  `overwrite_source` shows that an overwrite in the running set needs either
  a coin in the set before the block keyed by the same txid, or an earlier
  transaction of the block with the same txid, which is an equal body or a
  double-SHA-256 collision. Ruling out the first case needs an argument over
  the whole chain history (BIP34 makes coinbases at different heights
  differ, and every non-coinbase transaction descends from coinbases).
  `Consensus/ChainFreshOutpoints.lean` makes that argument over a valid
  chain, under a no-collision hypothesis on the chain's transactions and a
  hypothesis on the coinbases below the BIP34 height
  (`ValidChain.coreFresh`).

  Checked claims:

  * `bip30Rule_holds_iff`: the rule holds exactly when, if BIP30 is
    enforced, no output of any transaction of the block is keyed by an
    outpoint of the set before the block.
  * `bip30Enforced_iff`: BIP30 is enforced exactly when the block is not a
    repeat block and the header at the BIP34 height is not `BIP34Hash`, or
    the height is at least the limit.
  * `bip30Rule_holds_of_not_enforced`: where BIP30 is not enforced, every
    block passes.
  * `mainnet_bip30Enforced_of_le_bip34Height`,
    `mainnet_bip30Enforced_of_limit_le`,
    `mainnet_not_bip30Enforced_of_ancestor`,
    `mainnet_not_bip30Enforced_of_repeat`: on mainnet BIP30 is enforced up
    to height 227,931 outside the two repeat blocks and from 1,983,702 on,
    and not enforced on the chain through `BIP34Hash` in between, nor for
    the two repeat blocks.
  * `UtxoSet.mem_applyTxs`: an outpoint in the set after a list of
    transactions was in the set before or is created by one of them.
  * `createsNoUnspent_running_of_createsNoUnspent`: the block-level
    condition and distinct txids give the per-transaction condition against
    the running set for every transaction.
  * `not_createsNoUnspent_of_mem`, `spend_then_recreate`: the two ways the
    per-transaction condition holds and the block-level one fails.
  * `overwrite_source`: a transaction that creates an outpoint the running
    set holds has the txid of a coin in the set before the block, or of an
    earlier transaction of the block, whose body is then equal to its own or
    collides with it under double SHA-256.
-/

namespace BtcLean.Consensus

namespace ChainParams

/-- The block at `height` with hash `hash` is one of the blocks exempt from
BIP30 (`IsBIP30Repeat`). -/
def IsBip30Repeat (p : ChainParams) (height : Nat) (hash : Hash256) : Prop :=
  (height, hash) ∈ p.bip30Repeats

/-- Decides `IsBip30Repeat` by list membership. -/
instance instDecidableIsBip30Repeat (p : ChainParams) (height : Nat) (hash : Hash256) :
    Decidable (p.IsBip30Repeat height hash) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- Whether `ConnectBlock` checks BIP30 for the block with header `header`
whose previous headers are `previous` (so whose height is their number):
`fEnforceBIP30 || pindex->nHeight >= BIP34_IMPLIES_BIP30_LIMIT`, where
`fEnforceBIP30` holds when the block is not a repeat block and the parent
has no ancestor at the BIP34 height with hash `BIP34Hash`. -/
def Bip30Enforced (p : ChainParams) (previous : List BlockHeader) (header : BlockHeader) :
    Prop :=
  (¬ p.IsBip30Repeat previous.length header.hash ∧
      ¬ (p.bip34Height < previous.length ∧
        (ancestorHeaders previous.length previous p.bip34Height).head?.map BlockHeader.hash =
          some p.bip34Hash))
    ∨ p.bip34ImpliesBip30Limit ≤ previous.length

/-- Decides `Bip30Enforced`. -/
instance instDecidableBip30Enforced (p : ChainParams) (previous : List BlockHeader)
    (header : BlockHeader) : Decidable (p.Bip30Enforced previous header) :=
  inferInstanceAs (Decidable (_ ∨ _))

end ChainParams

/-- No output of any of `txs` is keyed by an outpoint `utxos` holds
(`!view.HaveCoin(COutPoint(tx->GetHash(), o))` for every transaction and
output index). -/
def CreatesNoUnspent (utxos : UtxoSet) (txs : List Tx) : Prop :=
  ∀ tx ∈ txs, ∀ o ∈ tx.body.creates.map Prod.fst, o ∉ utxos

/-- Decides `CreatesNoUnspent` by lookups. -/
instance instDecidableCreatesNoUnspent (utxos : UtxoSet) (txs : List Tx) :
    Decidable (CreatesNoUnspent utxos txs) :=
  decidable_of_iff (∀ tx ∈ txs, ∀ o ∈ tx.body.creates.map Prod.fst, utxos.lookup o = none)
    (by simp only [Finmap.lookup_eq_none]; rfl)

/-- The BIP30 rule over (previous headers tip-first, set before the block,
block): if BIP30 is enforced for the block, no output of its transactions is
keyed by an outpoint of the set (`bad-txns-BIP30`). -/
def bip30Rule (p : ChainParams) : Rule (List BlockHeader × UtxoSet × Block) :=
  Rule.ofDecidable fun input =>
    p.Bip30Enforced input.1 input.2.2.header → CreatesNoUnspent input.2.1 input.2.2.txs.val

/-- The BIP30 rule holds exactly when, if BIP30 is enforced for the block,
no output of any of its transactions, the coinbase included, is keyed by an
outpoint of the set before the block. -/
theorem bip30Rule_holds_iff (p : ChainParams) (previous : List BlockHeader) (utxos : UtxoSet)
    (block : Block) :
    (bip30Rule p).Holds (previous, utxos, block) ↔
      (p.Bip30Enforced previous block.header →
        ∀ tx ∈ block.txs.val, ∀ o ∈ tx.body.creates.map Prod.fst, o ∉ utxos) :=
  Iff.rfl

/-- BIP30 is enforced exactly when the block is not a repeat block and the
header at the BIP34 height is missing or is not `BIP34Hash`, or the height
is at least `bip34ImpliesBip30Limit`. -/
theorem bip30Enforced_iff (p : ChainParams) (previous : List BlockHeader)
    (header : BlockHeader) :
    p.Bip30Enforced previous header ↔
      ((previous.length, header.hash) ∉ p.bip30Repeats ∧
          ¬ (p.bip34Height < previous.length ∧
            (ancestorHeaders previous.length previous p.bip34Height).head?.map
              BlockHeader.hash = some p.bip34Hash))
        ∨ p.bip34ImpliesBip30Limit ≤ previous.length :=
  Iff.rfl

/-- Where BIP30 is not enforced, every block passes the rule, whatever it
overwrites. -/
theorem bip30Rule_holds_of_not_enforced {p : ChainParams} {previous : List BlockHeader}
    (utxos : UtxoSet) {block : Block} (h : ¬ p.Bip30Enforced previous block.header) :
    (bip30Rule p).Holds (previous, utxos, block) :=
  fun he => absurd he h

/-- On mainnet, up to height 227,931, BIP30 is enforced for every block
that is not a repeat block. -/
theorem mainnet_bip30Enforced_of_le_bip34Height {previous : List BlockHeader}
    {header : BlockHeader} (hle : previous.length ≤ 227931)
    (hrepeat : ¬ ChainParams.mainnet.IsBip30Repeat previous.length header.hash) :
    ChainParams.mainnet.Bip30Enforced previous header := by
  refine Or.inl ⟨hrepeat, fun ⟨hlt, _⟩ => ?_⟩
  change 227931 < previous.length at hlt
  omega

/-- On mainnet, from height 1,983,702 on, BIP30 is enforced for every
block. -/
theorem mainnet_bip30Enforced_of_limit_le {previous : List BlockHeader}
    (header : BlockHeader) (hle : 1983702 ≤ previous.length) :
    ChainParams.mainnet.Bip30Enforced previous header :=
  Or.inr hle

/-- On mainnet, below height 1,983,702, BIP30 is not enforced for a block
whose previous headers reach above height 227,931 and have `BIP34Hash` at
that height. -/
theorem mainnet_not_bip30Enforced_of_ancestor {previous : List BlockHeader}
    (header : BlockHeader) (hlt : previous.length < 1983702)
    (hbelow : 227931 < previous.length)
    (hancestor : (ancestorHeaders previous.length previous 227931).head?.map BlockHeader.hash =
      some ChainParams.mainnetBip34Hash) :
    ¬ ChainParams.mainnet.Bip30Enforced previous header := by
  rintro (⟨-, hne⟩ | hle)
  · exact hne ⟨hbelow, hancestor⟩
  · exact absurd hle (by simpa [ChainParams.mainnet] using hlt)

/-- On mainnet, BIP30 is not enforced for the block at height 91,842 with
hash `bip30RepeatHash91842`, nor for the block at height 91,880 with hash
`bip30RepeatHash91880`. -/
theorem mainnet_not_bip30Enforced_of_repeat {previous : List BlockHeader}
    {header : BlockHeader}
    (h : (previous.length = 91842 ∧ header.hash = ChainParams.bip30RepeatHash91842) ∨
      (previous.length = 91880 ∧ header.hash = ChainParams.bip30RepeatHash91880)) :
    ¬ ChainParams.mainnet.Bip30Enforced previous header := by
  have hrepeat : ChainParams.mainnet.IsBip30Repeat previous.length header.hash := by
    rcases h with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;>
      simp [ChainParams.IsBip30Repeat, ChainParams.mainnet, hl, hh]
  have hlt : previous.length < 1983702 := by omega
  rintro (⟨hne, -⟩ | hle)
  · exact hne hrepeat
  · exact absurd hle (by simpa [ChainParams.mainnet] using hlt)

/-! ## Relation to the per-transaction condition -/

/-- An outpoint in the set after a list of transactions was in the set
before them or is created by one of them. -/
theorem _root_.BtcLean.UtxoSet.mem_applyTxs {utxos : UtxoSet} {height : Nat} {o : OutPoint} :
    ∀ {txs : List Tx}, o ∈ utxos.applyTxs height txs →
      o ∈ utxos ∨ ∃ tx ∈ txs, o ∈ tx.body.creates.map Prod.fst
  | [], h => Or.inl h
  | tx :: txs, h => by
    rw [UtxoSet.applyTxs_cons] at h
    rcases UtxoSet.mem_applyTxs h with hmem | ⟨t, ht, hcreates⟩
    · change o ∈ (utxos.spend tx.body.spends).create _ at hmem
      rcases UtxoSet.mem_create.mp hmem with hspend | hnew
      · exact Or.inl (UtxoSet.mem_spend.mp hspend).1
      · rw [TxBody.creates_stamped_keys] at hnew
        exact Or.inr ⟨tx, List.mem_cons_self, hnew⟩
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hcreates⟩

/-- When no output of a block's transactions is keyed by an outpoint of the
set before the block, and the transactions' txids are pairwise distinct,
every transaction, coinbase included, creates no outpoint of the set as
updated by the transactions before it: the condition
`Tx.Admissible.creates_do_not_overwrite` states for one transaction. -/
theorem createsNoUnspent_running_of_createsNoUnspent {utxos : UtxoSet} {height : Nat}
    {txs : List Tx} (h : CreatesNoUnspent utxos txs) (hdistinct : (txs.map Tx.txid).Nodup)
    (i : Nat) (hi : i < txs.length) :
    ∀ o ∈ txs[i].body.creates.map Prod.fst, o ∉ utxos.applyTxs height (txs.take i) := by
  intro o ho hmem
  rcases UtxoSet.mem_applyTxs hmem with hpre | ⟨t, ht, hcreates⟩
  · exact h txs[i] (List.getElem_mem hi) o ho hpre
  · have htxid : t.txid = txs[i].txid :=
      (TxBody.txid_of_mem_creates hcreates).symm.trans (TxBody.txid_of_mem_creates ho)
    have hsplit : txs.map Tx.txid = (txs.take i).map Tx.txid ++ (txs.drop i).map Tx.txid := by
      rw [← List.map_append, List.take_append_drop]
    rw [hsplit] at hdistinct
    have hdrop : txs[i].txid ∈ (txs.drop i).map Tx.txid :=
      List.mem_map_of_mem (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self)
    have htake : txs[i].txid ∈ (txs.take i).map Tx.txid := by
      rw [← htxid]
      exact List.mem_map_of_mem ht
    exact List.disjoint_of_nodup_append hdistinct htake hdrop

/-- The block-level condition fails when the set before the block holds an
outpoint some transaction of the block creates. In particular a coinbase
recreating an unspent output fails it, although
`Tx.Admissible.creates_do_not_overwrite` is a premise of non-coinbase
transactions only. -/
theorem not_createsNoUnspent_of_mem {utxos : UtxoSet} {txs : List Tx} {tx : Tx}
    (htx : tx ∈ txs) {i : Nat} (hi : i < tx.body.outputs.val.length)
    (hmem : (⟨tx.body.txid, UInt32.ofNat i⟩ : OutPoint) ∈ utxos) :
    ¬ CreatesNoUnspent utxos txs :=
  fun h => h tx htx _ (List.mem_map_of_mem (tx.body.mem_creates hi)) hmem

/-- Spend, then recreate: when the set before the block holds the outpoint
`o` keyed by `later`'s txid and an output index of `later`, and `earlier`
spends `o` without itself creating it, the block-level condition fails for
any transaction list containing `later`, while the set after `earlier` no
longer holds `o`, so the per-transaction condition for `later` does not see
it. -/
theorem spend_then_recreate {utxos : UtxoSet} {provenance : Provenance} {earlier later : Tx}
    {txs : List Tx} (hlater : later ∈ txs) {i : Nat} (hi : i < later.body.outputs.val.length)
    (hmem : (⟨later.body.txid, UInt32.ofNat i⟩ : OutPoint) ∈ utxos)
    (hspent : (⟨later.body.txid, UInt32.ofNat i⟩ : OutPoint) ∈ earlier.body.spends)
    (hnew : (⟨later.body.txid, UInt32.ofNat i⟩ : OutPoint) ∉
      earlier.body.creates.map Prod.fst) :
    ¬ CreatesNoUnspent utxos txs ∧
      (⟨later.body.txid, UInt32.ofNat i⟩ : OutPoint) ∉ utxos.apply provenance earlier.body := by
  refine ⟨not_createsNoUnspent_of_mem hlater hi hmem, fun habs => ?_⟩
  rw [← Finmap.lookup_isSome, UtxoSet.lookup_apply_of_mem_spends hspent hnew] at habs
  cases habs

/-- A transaction of a block that creates an outpoint the set holds after
the transactions before it either has the txid of a coin in the set before
the block, or has the txid of an earlier transaction of the block, whose body
is then equal to its own or collides with it under double SHA-256. -/
theorem overwrite_source {utxos : UtxoSet} {height : Nat} {txs : List Tx} {i : Nat}
    (hi : i < txs.length) {o : OutPoint} (ho : o ∈ txs[i].body.creates.map Prod.fst)
    (hmem : o ∈ utxos.applyTxs height (txs.take i)) :
    (o ∈ utxos ∧ o.txid = txs[i].txid) ∨
      ∃ j, ∃ hj : j < i, (txs[j]'(by omega)).body = txs[i].body ∨
        Sha256.Collision (Serialize.Codec.encode (txs[j]'(by omega)).body)
          (Serialize.Codec.encode txs[i].body) := by
  rcases UtxoSet.mem_applyTxs hmem with hpre | ⟨t, ht, hcreates⟩
  · exact Or.inl ⟨hpre, TxBody.txid_of_mem_creates ho⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hji : j < i := by
      have := List.length_take_le' i txs
      simp only [List.length_take] at hj
      omega
    refine Or.inr ⟨j, hji, ?_⟩
    have htxid : (txs[j]'(by omega)).txid = txs[i].txid := by
      have h₁ := TxBody.txid_of_mem_creates hcreates
      have h₂ := TxBody.txid_of_mem_creates ho
      simp only [List.getElem_take] at h₁
      exact h₁.symm.trans h₂
    exact Tx.txid_binding htxid

end BtcLean.Consensus
