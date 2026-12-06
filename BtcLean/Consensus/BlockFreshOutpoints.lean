import BtcLean.Consensus.ConnectBlock
/-!
  # Fresh outpoints inside a block

  This module shows that in a block that connects, no transaction creates
  an outpoint the running set holds after its spends, from two facts:
  no output of the block is keyed by an outpoint of the set before the block
  (`CreatesNoUnspent`, the BIP30 condition), and no two transactions of the
  block have serialized bodies that collide under double SHA-256
  (`NoTxidCollision`).

  Collision resistance is a hypothesis over the transactions at hand, never
  an axiom. `NoTxidCollision txs` says only that the given list has no
  collision, a claim one could refute by exhibiting two of its transactions.
  The global `CollisionResistant Sha256.sha256d` implies it
  (`NoTxidCollision.of_collisionResistant`), but that global form is false
  for a function into 32-byte strings, so a theorem stated under it would
  hold vacuously; the theorems here take the restricted form.

  ## The argument

  Suppose transactions `j < i` of the block have the same txid. Then they
  have the same body, so transaction `i` is not the coinbase and spends an
  outpoint `o` that transaction `j` already spent. The input checks find `o`
  in Core's running view at both `j` and `i`, so some transaction `k` with
  `j ≤ k < i` recreated `o` after `j` removed it. Where did `o` come from
  before `j`? Either from the set before the block, and then `k` creates an
  outpoint of that set, which `CreatesNoUnspent` excludes; or from a
  transaction `v < j`, and then `v` and `k` have the txid `o.txid`, a
  repeated txid with a later index `k < i`. Strong induction on `i` closes
  the argument: the txids of a block that connects are pairwise distinct
  (`BlockConnects.txid_ne_of_createsNoUnspent`).

  A created outpoint the running set holds after the transaction's spends
  was in the set before the block, which `CreatesNoUnspent` excludes, or was
  created by an earlier transaction of the block with the same txid, which
  the distinctness excludes. This holds for the tree's running set
  (`UtxoSet.applyTxs`) and for Core's (`UtxoSet.applyTxsCore`), since both
  hold only outpoints of the set before the block or of earlier
  transactions.

  Where BIP30 is enforced, `CreatesNoUnspent` is the `bip30` conjunct of
  `BlockConnects`, so the only hypothesis left is `NoTxidCollision`
  (`BlockConnects.fresh_of_bip30Enforced`). Where it is not enforced, the
  condition needs the chain's history; `Consensus/ChainFreshOutpoints.lean`
  derives it over a valid chain.

  Checked claims:

  * `NoTxidCollision.body_eq`: without collisions, two listed transactions
    with the same txid have the same body.
  * `NoTxidCollision.of_collisionResistant`: collision resistance of
    `sha256d` gives `NoTxidCollision` for every list.
  * `UtxoSet.mem_applyTxsCore_take`: an outpoint in Core's running set
    before transaction `m` is in the set before the block or is created by
    a transaction before `m`.
  * `UtxoSet.mem_applyCore_spendable`,
    `UtxoSet.mem_applyTxsCore_take_spendable`: an outpoint in Core's set
    after a transaction, or before transaction `m` of a block, was there
    before or is created with a spendable output.
  * `UtxoSet.mem_applyTxsCore_take_of_mem_spends`: an outpoint spent by
    transaction `j` and in Core's running set before transaction `m > j` is
    created by a transaction `k` with `j ≤ k < m`.
  * `BlockConnects.txid_ne_of_createsNoUnspent`: in a block that connects
    and satisfies `CreatesNoUnspent`, without collisions, no two
    transactions have the same txid.
  * `BlockConnects.fresh_of_createsNoUnspent`,
    `BlockConnects.coreFresh_of_createsNoUnspent`: in such a block, no
    transaction creates an outpoint the tree's running set, or Core's,
    holds after its spends.
  * `BlockConnects.fresh_of_bip30Enforced`: the same where BIP30 is
    enforced, with no hypothesis but `NoTxidCollision`.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- No two transactions of `txs` have witness-free serializations that
collide under double SHA-256. -/
def NoTxidCollision (txs : List Tx) : Prop :=
  ∀ t₁ ∈ txs, ∀ t₂ ∈ txs,
    ¬ Sha256.Collision (Serialize.Codec.encode t₁.body) (Serialize.Codec.encode t₂.body)

/-- Without collisions among `txs`, two transactions of `txs` with the same
txid have the same body. -/
theorem NoTxidCollision.body_eq {txs : List Tx} (h : NoTxidCollision txs) {t₁ t₂ : Tx}
    (h₁ : t₁ ∈ txs) (h₂ : t₂ ∈ txs) (htxid : t₁.txid = t₂.txid) : t₁.body = t₂.body :=
  (Tx.txid_binding htxid).resolve_right (h t₁ h₁ t₂ h₂)

/-- When `sha256d` is collision-resistant, no list of transactions has a
collision. -/
theorem NoTxidCollision.of_collisionResistant (h : CollisionResistant Sha256.sha256d)
    (txs : List Tx) : NoTxidCollision txs :=
  fun _ _ _ _ => h _ _

/-- A sublist of a list without collisions has none. -/
theorem NoTxidCollision.mono {txs txs' : List Tx} (h : NoTxidCollision txs)
    (hsub : txs' ⊆ txs) : NoTxidCollision txs' :=
  fun t₁ h₁ t₂ h₂ => h t₁ (hsub h₁) t₂ (hsub h₂)

/-- Two transactions with the same body are both coinbase-shaped or both
not. -/
theorem _root_.BtcLean.Tx.coinbase_iff_of_body_eq {t₁ t₂ : Tx} (h : t₁.body = t₂.body) :
    t₁.Coinbase ↔ t₂.Coinbase := by
  unfold Tx.Coinbase
  rw [h]

/-! ## Membership in the running sets -/

/-- An outpoint in the set after Core's action of a transaction was in the
set and not spent by it, or is created by it. -/
theorem _root_.BtcLean.UtxoSet.mem_applyCore {utxos : UtxoSet} {provenance : Provenance}
    {body : TxBody} {o : OutPoint} (h : o ∈ utxos.applyCore provenance body) :
    (o ∈ utxos ∧ o ∉ body.spends) ∨ o ∈ body.creates.map Prod.fst := by
  unfold UtxoSet.applyCore at h
  rcases UtxoSet.mem_create.mp h with hspend | hnew
  · exact Or.inl (UtxoSet.mem_spend.mp hspend)
  · right
    rw [← TxBody.creates_stamped_keys body provenance]
    exact (List.filter_sublist.map Prod.fst).subset hnew

/-- An outpoint in the set after Core's action of a transaction was in the
set and not spent by it, or is created by it with an output whose
scriptPubKey is spendable. -/
theorem _root_.BtcLean.UtxoSet.mem_applyCore_spendable {utxos : UtxoSet}
    {provenance : Provenance} {body : TxBody} {o : OutPoint}
    (h : o ∈ utxos.applyCore provenance body) :
    (o ∈ utxos ∧ o ∉ body.spends) ∨
      ∃ out, (o, out) ∈ body.creates ∧ out.scriptPubKey.isUnspendable = false := by
  unfold UtxoSet.applyCore at h
  rcases UtxoSet.mem_create.mp h with hspend | hnew
  · exact Or.inl (UtxoSet.mem_spend.mp hspend)
  · right
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hnew
    obtain ⟨hstamped, hspendable⟩ := List.mem_filter.mp hentry
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hstamped
    exact ⟨e.2, he, by simpa [Coin.isSpendable] using hspendable⟩

/-- Core's fold over a list followed by one transaction is Core's action of
that transaction on the fold over the list. -/
theorem _root_.BtcLean.UtxoSet.applyTxsCore_concat (utxos : UtxoSet) (height : Nat)
    (txs : List Tx) (tx : Tx) :
    utxos.applyTxsCore height (txs ++ [tx])
      = (utxos.applyTxsCore height txs).applyCore (tx.blockProvenance height) tx.body := by
  simp [UtxoSet.applyTxsCore, List.foldl_append]

/-- An outpoint in Core's running set before transaction `m` was in the set
before the block, or is created by a transaction before `m`. -/
theorem _root_.BtcLean.UtxoSet.mem_applyTxsCore_take {utxos : UtxoSet} {height : Nat}
    {txs : List Tx} {o : OutPoint} :
    ∀ {m : Nat}, m ≤ txs.length → o ∈ utxos.applyTxsCore height (txs.take m) →
      o ∈ utxos ∨ ∃ v, ∃ hv : v < txs.length, v < m ∧ o ∈ txs[v].body.creates.map Prod.fst
  | 0, _, h => Or.inl (by simpa [UtxoSet.applyTxsCore] using h)
  | m + 1, hm, h => by
    rw [List.take_succ_eq_append_getElem (by omega), UtxoSet.applyTxsCore_concat] at h
    rcases UtxoSet.mem_applyCore h with ⟨hprev, -⟩ | hnew
    · rcases UtxoSet.mem_applyTxsCore_take (by omega) hprev with hpre | ⟨v, hv, hvm, hcreates⟩
      · exact Or.inl hpre
      · exact Or.inr ⟨v, hv, by omega, hcreates⟩
    · exact Or.inr ⟨m, by omega, by omega, hnew⟩

/-- An outpoint in Core's running set before transaction `m` was in the set
before the block, or is created by a transaction before `m` with an output
whose scriptPubKey is spendable. -/
theorem _root_.BtcLean.UtxoSet.mem_applyTxsCore_take_spendable {utxos : UtxoSet}
    {height : Nat} {txs : List Tx} {o : OutPoint} :
    ∀ {m : Nat}, m ≤ txs.length → o ∈ utxos.applyTxsCore height (txs.take m) →
      o ∈ utxos ∨ ∃ v, ∃ hv : v < txs.length, v < m ∧
        ∃ out, (o, out) ∈ txs[v].body.creates ∧ out.scriptPubKey.isUnspendable = false
  | 0, _, h => Or.inl (by simpa [UtxoSet.applyTxsCore] using h)
  | m + 1, hm, h => by
    rw [List.take_succ_eq_append_getElem (by omega), UtxoSet.applyTxsCore_concat] at h
    rcases UtxoSet.mem_applyCore_spendable h with ⟨hprev, -⟩ | hnew
    · rcases UtxoSet.mem_applyTxsCore_take_spendable (by omega) hprev with
        hpre | ⟨v, hv, hvm, hcreates⟩
      · exact Or.inl hpre
      · exact Or.inr ⟨v, hv, by omega, hcreates⟩
    · exact Or.inr ⟨m, by omega, by omega, hnew⟩

/-- An outpoint that transaction `j` spends and that Core's running set
holds before a later transaction `m` is created by a transaction `k` with
`j ≤ k < m`: once spent, it returns only by being created again. -/
theorem _root_.BtcLean.UtxoSet.mem_applyTxsCore_take_of_mem_spends {utxos : UtxoSet}
    {height : Nat} {txs : List Tx} {o : OutPoint} {j : Nat} (hj : j < txs.length)
    (hspent : o ∈ txs[j].body.spends) :
    ∀ {m : Nat}, j < m → m ≤ txs.length → o ∈ utxos.applyTxsCore height (txs.take m) →
      ∃ k, ∃ hk : k < txs.length, j ≤ k ∧ k < m ∧ o ∈ txs[k].body.creates.map Prod.fst
  | 0, hjm, _, _ => absurd hjm (Nat.not_lt_zero _)
  | m + 1, hjm, hm, h => by
    rw [List.take_succ_eq_append_getElem (by omega), UtxoSet.applyTxsCore_concat] at h
    rcases UtxoSet.mem_applyCore h with ⟨hprev, hnot⟩ | hnew
    · by_cases hjm' : j < m
      · obtain ⟨k, hk, hjk, hkm, hcreates⟩ :=
          UtxoSet.mem_applyTxsCore_take_of_mem_spends hj hspent hjm' (by omega) hprev
        exact ⟨k, hk, hjk, by omega, hcreates⟩
      · have hjeq : j = m := by omega
        subst hjeq
        exact absurd hspent hnot
    · exact ⟨m, by omega, by omega, by omega, hnew⟩

/-- An outpoint in the tree's running set before transaction `m` was in the
set before the block, or is created by a transaction before `m`. -/
theorem _root_.BtcLean.UtxoSet.mem_applyTxs_take {utxos : UtxoSet} {height : Nat}
    {txs : List Tx} {o : OutPoint} {m : Nat}
    (h : o ∈ utxos.applyTxs height (txs.take m)) :
    o ∈ utxos ∨ ∃ v, ∃ hv : v < txs.length, v < m ∧ o ∈ txs[v].body.creates.map Prod.fst := by
  rcases UtxoSet.mem_applyTxs h with hpre | ⟨t, ht, hcreates⟩
  · exact Or.inl hpre
  · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem ht
    simp only [List.length_take] at hv
    refine Or.inr ⟨v, by omega, by omega, ?_⟩
    simpa only [List.getElem_take] using hcreates

/-! ## Distinct txids inside a block -/

/-- Every transaction of a block that connects, after the first, satisfies
the non-coinbase premises `Tx.WellFormed`. -/
theorem BlockConnects.wellFormed_of_pos {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b) {i : Nat}
    (hi : i < b.txs.val.length) (hpos : 0 < i) : b.txs.val[i].WellFormed := by
  have hstateless := (Block.statelessChecks_iff _ _ _).mp
    ((blockStatelessRule_check_iff _ _ _).mp (((blockStatelessRule _).check_iff _).mpr h.stateless))
  obtain ⟨-, -, ⟨coinbase, rest, htxs, -, hrest⟩, -⟩ := hstateless
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hpos
  apply hrest
  simp only [htxs, Nat.zero_add, List.getElem_cons_succ]
  exact List.getElem_mem _

/-- The first transaction of a block that connects is coinbase-shaped. -/
theorem BlockConnects.coinbase_zero {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b)
    (hi : 0 < b.txs.val.length) : b.txs.val[0].Coinbase := by
  have hstateless := (Block.statelessChecks_iff _ _ _).mp
    ((blockStatelessRule_check_iff _ _ _).mp (((blockStatelessRule _).check_iff _).mpr h.stateless))
  obtain ⟨-, -, ⟨coinbase, rest, htxs, hcb, -⟩, -⟩ := hstateless
  simp only [htxs, List.getElem_cons_zero]
  exact hcb.coinbase

/-- In a block that connects onto a state, when no output of the block is
keyed by an outpoint of the state's coin set and no two of its transactions
collide, no two transactions of the block have the same txid. -/
theorem BlockConnects.txid_ne_of_createsNoUnspent {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b)
    (hnew : CreatesNoUnspent s.utxos b.txs.val) (hcollision : NoTxidCollision b.txs.val) :
    ∀ i (hi : i < b.txs.val.length) j (hj : j < i),
      (b.txs.val[j]'(by omega)).txid ≠ b.txs.val[i].txid := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi j hji htxid
    have hbody := hcollision.body_eq (List.getElem_mem _) (List.getElem_mem _) htxid
    have hwf := h.wellFormed_of_pos hi (by omega)
    have hcbj : ¬ (b.txs.val[j]'(by omega)).Coinbase :=
      (Tx.coinbase_iff_of_body_eq hbody).not.mpr hwf.not_coinbase
    obtain ⟨input, hinput⟩ := List.exists_mem_of_ne_nil _ hwf.inputsNonempty
    have hspends : input.prevout ∈ b.txs.val[i].body.spends :=
      List.mem_map_of_mem hinput
    have hspendsj : input.prevout ∈ (b.txs.val[j]'(by omega)).body.spends := by
      rw [hbody]
      exact hspends
    have hinputs : BlockInputsValidCore s.utxos s.height b.txs.val := h.inputs
    have hat_i := (hinputs i hi hwf.not_coinbase).spends_mem _ hspends
    have hat_j := (hinputs j (by omega) hcbj).spends_mem _ hspendsj
    obtain ⟨k, hk, hjk, hki, hcreates⟩ :=
      UtxoSet.mem_applyTxsCore_take_of_mem_spends (by omega) hspendsj hji hi.le hat_i
    rcases UtxoSet.mem_applyTxsCore_take (by omega) hat_j with hpre | ⟨v, hv, hvj, hcreatesv⟩
    · exact hnew _ (List.getElem_mem hk) _ hcreates hpre
    · apply ih k hki hk v (by omega)
      exact (TxBody.txid_of_mem_creates hcreatesv).symm.trans
        (TxBody.txid_of_mem_creates hcreates)

/-- In a block that connects onto a state, when no output of the block is
keyed by an outpoint of the state's coin set and no two of its transactions
collide, no transaction creates an outpoint that the tree's running set
holds after the transaction's spends. -/
theorem BlockConnects.fresh_of_createsNoUnspent {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b)
    (hnew : CreatesNoUnspent s.utxos b.txs.val) (hcollision : NoTxidCollision b.txs.val) :
    ∀ i (hi : i < b.txs.val.length), ∀ o ∈ b.txs.val[i].body.creates.map Prod.fst,
      o ∉ (s.utxos.applyTxs s.height (b.txs.val.take i)).spend b.txs.val[i].body.spends := by
  intro i hi o ho hmem
  rcases UtxoSet.mem_applyTxs_take (UtxoSet.mem_spend.mp hmem).1 with hpre | ⟨v, hv, hvi, hv'⟩
  · exact hnew _ (List.getElem_mem hi) o ho hpre
  · exact h.txid_ne_of_createsNoUnspent hnew hcollision i hi v hvi
      ((TxBody.txid_of_mem_creates hv').symm.trans (TxBody.txid_of_mem_creates ho))

/-- In a block that connects onto a state, when no output of the block is
keyed by an outpoint of the state's coin set and no two of its transactions
collide, no transaction creates an outpoint that Core's running set holds
after the transaction's spends: Core's `AddCoin` never meets an unspent coin
at a created outpoint. -/
theorem BlockConnects.coreFresh_of_createsNoUnspent {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b)
    (hnew : CreatesNoUnspent s.utxos b.txs.val) (hcollision : NoTxidCollision b.txs.val) :
    ∀ i (hi : i < b.txs.val.length), ∀ o ∈ b.txs.val[i].body.creates.map Prod.fst,
      o ∉ (s.utxos.applyTxsCore s.height (b.txs.val.take i)).spend b.txs.val[i].body.spends := by
  intro i hi o ho hmem
  rcases UtxoSet.mem_applyTxsCore_take hi.le (UtxoSet.mem_spend.mp hmem).1 with
    hpre | ⟨v, hv, hvi, hv'⟩
  · exact hnew _ (List.getElem_mem hi) o ho hpre
  · exact h.txid_ne_of_createsNoUnspent hnew hcollision i hi v hvi
      ((TxBody.txid_of_mem_creates hv').symm.trans (TxBody.txid_of_mem_creates ho))

/-- In a block that connects onto a state where BIP30 is enforced, when no
two of its transactions collide, no transaction creates an outpoint that the
tree's running set holds after the transaction's spends. -/
theorem BlockConnects.fresh_of_bip30Enforced {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b)
    (henforced : params.Bip30Enforced s.headers b.header)
    (hcollision : NoTxidCollision b.txs.val) :
    ∀ i (hi : i < b.txs.val.length), ∀ o ∈ b.txs.val[i].body.creates.map Prod.fst,
      o ∉ (s.utxos.applyTxs s.height (b.txs.val.take i)).spend b.txs.val[i].body.spends :=
  h.fresh_of_createsNoUnspent (h.bip30 henforced) hcollision

end BtcLean.Consensus
