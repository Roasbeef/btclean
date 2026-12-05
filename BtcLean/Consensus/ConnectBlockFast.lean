import BtcLean.Chainstate.Locality
import BtcLean.Chainstate.CoinMap
import BtcLean.Consensus.ValidChain
/-!
  # Connecting blocks over an executable coin set

  `connectBlock` keeps the coin set as a `UtxoSet`, a `Finmap`, so each
  lookup and update walks the whole set, and folding it over a chain takes
  time quadratic in the chain's length. This module checks the same thing
  over a chain state whose coin set is a hash map, `CoinMap`, and proves the
  result equal to `connectBlock` and `connectBlocks` under the abstraction
  `FastChainState.toChainState`. The specification is not changed.

  The checker does not restate a single rule. A block reads Core's coin set
  only at the outpoints its transactions spend and create
  (`txsCoinKeys`): the BIP30 rule asks whether the created outpoints are
  held, and the input checks and the coin lists of the other rules read the
  spent outpoints from Core's running view inside the block, which starts
  from the set and changes only at those outpoints. So the checker copies
  the coins at those outpoints into a small `UtxoSet` (`CoinMap.restrict`),
  runs `connectBlockVerdict` unchanged on the state with that set, and
  writes the small set's entries at those outpoints back into the map
  (`CoinMap.writeBack`). Each block then costs time in its own size, not the
  chain's.

  Checked claims:

  * `UtxoSet.lookup_applyTxsCore_congr`: sets that agree at an outpoint
    agree there after Core's fold of the same transactions.
  * `UtxoSet.lookup_applyTxsCore_of_notMem`: Core's fold leaves lookup
    untouched at an outpoint the transactions neither spend nor create.
  * `UtxoSet.blockSpentCoinsCore?_congr`,
    `UtxoSet.checkBlockInputsCore_congr`, `createsNoUnspent_congr`: Core's
    coin lists, the input checks and the BIP30 condition of a list of
    transactions are the same on two sets that agree at the outpoints the
    transactions spend and create.
  * `connectBlockVerdict_find?_congr`: the first rule of `BlockConnects`
    that fails is the same on two states with the same headers whose coin
    sets agree at those outpoints.
  * `fastConnectBlockVerdict_toChainState`: the fast verdict, mapped
    through the abstraction, is `connectBlockVerdict` on the abstraction.
  * `fastConnectBlock_toChainState`: the same for `connectBlock`.
  * `fastConnectBlocks_toChainState`: the fast fold over a list of blocks,
    mapped through the abstraction, is `connectBlocks` on the abstraction.
  * `FastChainState.toChainState_genesis`: the fast genesis state abstracts
    to `ChainState.genesis`.
-/

namespace BtcLean

open Consensus Consensus.Pow

/-- The outpoints a transaction reads or writes in the coin set: the ones it
spends, then the ones it creates. -/
def Tx.coinKeys (tx : Tx) : List OutPoint :=
  tx.body.spends ++ tx.body.creates.map Prod.fst

/-- The outpoints a list of transactions reads or writes in the coin set. -/
def txsCoinKeys (txs : List Tx) : List OutPoint :=
  txs.flatMap Tx.coinKeys

/-- An outpoint a transaction spends is among the keys of a list that starts
with it. -/
theorem mem_txsCoinKeys_of_mem_spends {tx : Tx} {txs : List Tx} {o : OutPoint}
    (h : o ∈ tx.body.spends) : o ∈ txsCoinKeys (tx :: txs) := by
  simp [txsCoinKeys, Tx.coinKeys, h]

/-- An outpoint a transaction creates is among the keys of a list that starts
with it. -/
theorem mem_txsCoinKeys_of_mem_creates {tx : Tx} {txs : List Tx} {o : OutPoint}
    (h : o ∈ tx.body.creates.map Prod.fst) : o ∈ txsCoinKeys (tx :: txs) := by
  simp only [txsCoinKeys, Tx.coinKeys, List.flatMap_cons, List.mem_append]
  exact Or.inl (Or.inr h)

/-- An outpoint among the keys of a list of transactions is among the keys of
the list with one more transaction in front. -/
theorem mem_txsCoinKeys_cons_of_mem {tx : Tx} {txs : List Tx} {o : OutPoint}
    (h : o ∈ txsCoinKeys txs) : o ∈ txsCoinKeys (tx :: txs) := by
  simp only [txsCoinKeys, List.flatMap_cons, List.mem_append] at h ⊢
  exact Or.inr h

/-- Sets that agree at an outpoint agree there after Core's fold of the same
transactions. -/
theorem UtxoSet.lookup_applyTxsCore_congr {height : Nat} {o : OutPoint} :
    ∀ {u v : UtxoSet} (txs : List Tx), u.lookup o = v.lookup o →
      (u.applyTxsCore height txs).lookup o = (v.applyTxsCore height txs).lookup o
  | _, _, [], h => h
  | u, v, tx :: txs, h => by
    rw [applyTxsCore_cons, applyTxsCore_cons]
    exact lookup_applyTxsCore_congr txs (lookup_applyCore_congr h _ _)

/-- Core's fold leaves lookup untouched at an outpoint the transactions
neither spend nor create. -/
theorem UtxoSet.lookup_applyTxsCore_of_notMem {height : Nat} {o : OutPoint} :
    ∀ {u : UtxoSet} {txs : List Tx}, o ∉ txsCoinKeys txs →
      (u.applyTxsCore height txs).lookup o = u.lookup o
  | _, [], _ => rfl
  | u, tx :: txs, h => by
    rw [applyTxsCore_cons, lookup_applyTxsCore_of_notMem
      fun hmem => h (mem_txsCoinKeys_cons_of_mem hmem)]
    exact lookup_applyCore_of_notMem (fun hmem => h (mem_txsCoinKeys_of_mem_spends hmem))
      fun hmem => h (mem_txsCoinKeys_of_mem_creates hmem)

/-- A transaction's spent coins are the same in two sets that agree at the
outpoints it spends. -/
theorem Tx.spentCoins?_congr {tx : Tx} {u v : UtxoSet}
    (h : ∀ o ∈ tx.body.spends, u.lookup o = v.lookup o) :
    tx.spentCoins? u = tx.spentCoins? v := by
  unfold Tx.spentCoins?
  generalize tx.body.spends = outpoints at h
  induction outpoints with
  | nil => rfl
  | cons o os ih =>
    simp only [List.mapM_cons, h o List.mem_cons_self,
      ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')]

/-- The coins `ConnectBlock` looks up for a transaction are the same in two
sets that agree at the outpoints it spends. -/
theorem Tx.inputCoins?_congr {tx : Tx} {u v : UtxoSet}
    (h : ∀ o ∈ tx.body.spends, u.lookup o = v.lookup o) :
    tx.inputCoins? u = tx.inputCoins? v := by
  unfold Tx.inputCoins?
  rw [Tx.spentCoins?_congr h]

/-- Two predicates that agree on the members of a list agree on whether all
of them hold. -/
private theorem all_congr_of_mem {l : List OutPoint} {p q : OutPoint → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q :=
  Bool.eq_iff_iff.mpr (by
    simp only [List.all_eq_true]
    exact forall₂_congr fun a ha => by rw [h a ha])

/-- The five `CheckTxInputs` checks of a transaction give the same answer on
two sets that agree at the outpoints it spends. -/
theorem Tx.checkInputs_congr {tx : Tx} {u v : UtxoSet} (height : Nat)
    (h : ∀ o ∈ tx.body.spends, u.lookup o = v.lookup o) :
    tx.checkInputs u height = tx.checkInputs v height := by
  have hvalues : tx.body.spends.map u.valueAt = tx.body.spends.map v.valueAt :=
    List.map_congr_left fun o ho => by rw [UtxoSet.valueAt, UtxoSet.valueAt, h o ho]
  have hpresent := all_congr_of_mem (p := fun o => (u.lookup o).isSome)
    (q := fun o => (v.lookup o).isSome) fun o ho => by rw [h o ho]
  have hmature := all_congr_of_mem
    (p := fun o => ((u.lookup o).map (·.isMature height)).getD true)
    (q := fun o => ((v.lookup o).map (·.isMature height)).getD true) fun o ho => by rw [h o ho]
  unfold Tx.checkInputs
  rw [hvalues, hpresent, hmature]

/-- Core's coin lists of a list of transactions are the same on two sets that
agree at the outpoints the transactions spend and create. -/
theorem UtxoSet.blockSpentCoinsCore?_congr {height : Nat} :
    ∀ {u v : UtxoSet} {txs : List Tx}, (∀ o ∈ txsCoinKeys txs, u.lookup o = v.lookup o) →
      u.blockSpentCoinsCore? height txs = v.blockSpentCoinsCore? height txs
  | _, _, [], _ => rfl
  | u, v, tx :: txs, h => by
    rw [blockSpentCoinsCore?_cons, blockSpentCoinsCore?_cons,
      Tx.inputCoins?_congr fun o ho => h o (mem_txsCoinKeys_of_mem_spends ho),
      blockSpentCoinsCore?_congr fun o ho =>
        lookup_applyCore_congr (h o (mem_txsCoinKeys_cons_of_mem ho)) _ _]

/-- The input checks of a list of transactions against Core's running view
give the same answer on two sets that agree at the outpoints the
transactions spend and create. -/
theorem UtxoSet.checkBlockInputsCore_congr {height : Nat} :
    ∀ {u v : UtxoSet} {txs : List Tx}, (∀ o ∈ txsCoinKeys txs, u.lookup o = v.lookup o) →
      u.checkBlockInputsCore height txs = v.checkBlockInputsCore height txs
  | _, _, [], _ => rfl
  | u, v, tx :: txs, h => by
    rw [checkBlockInputsCore, checkBlockInputsCore,
      Tx.checkInputs_congr height fun o ho => h o (mem_txsCoinKeys_of_mem_spends ho),
      checkBlockInputsCore_congr fun o ho =>
        lookup_applyCore_congr (h o (mem_txsCoinKeys_cons_of_mem ho)) _ _]

namespace Consensus

/-- The BIP30 condition of a list of transactions holds on one set exactly
when it holds on another that agrees with it at the outpoints the
transactions spend and create. -/
theorem createsNoUnspent_congr {u v : UtxoSet} {txs : List Tx}
    (h : ∀ o ∈ txsCoinKeys txs, u.lookup o = v.lookup o) :
    CreatesNoUnspent u txs ↔ CreatesNoUnspent v txs := by
  have hkey : ∀ tx ∈ txs, ∀ o ∈ tx.body.creates.map Prod.fst, (o ∉ u ↔ o ∉ v) := by
    intro tx htx o ho
    have hmem : o ∈ txsCoinKeys txs := by
      simp only [txsCoinKeys, List.mem_flatMap, Tx.coinKeys, List.mem_append]
      exact ⟨tx, htx, Or.inr ho⟩
    rw [← Finmap.lookup_eq_none, ← Finmap.lookup_eq_none, h o hmem]
  exact forall₂_congr fun tx htx => forall₂_congr fun o ho => hkey tx htx o ho

/-- Two predicates that agree on the members of a list find the same first
member. -/
private theorem find?_congr_of_mem {α : Type*} :
    ∀ {l : List α} {p q : α → Bool}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _, _, _ => rfl
  | a :: l, p, q, h => by
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      find?_congr_of_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Every rule of `BlockConnects` gives the same answer on two states with
the same headers whose coin sets agree at the outpoints the block's
transactions spend and create. -/
theorem blockConnectsRules_check_congr (pow : PowParams) (params : ChainParams)
    (headers : List BlockHeader) {u v : UtxoSet} (b : Block)
    (h : ∀ o ∈ txsCoinKeys b.txs.val, u.lookup o = v.lookup o) :
    ∀ rule ∈ blockConnectsRules pow params,
      rule.2.check (connectInput ⟨headers, u⟩ b) = rule.2.check (connectInput ⟨headers, v⟩ b) := by
  have hcoins := UtxoSet.blockSpentCoinsCore?_congr (height := headers.length) h
  have hbip30 := createsNoUnspent_congr h
  have hinputs : BlockInputsValidCore u headers.length b.txs.val ↔
      BlockInputsValidCore v headers.length b.txs.val := by
    rw [← UtxoSet.checkBlockInputsCore_iff, ← UtxoSet.checkBlockInputsCore_iff,
      UtxoSet.checkBlockInputsCore_congr h]
  intro rule hrule
  simp only [blockConnectsRules, List.mem_cons, List.not_mem_nil, or_false] at hrule
  unfold connectInput
  change rule.2.check (_, b, u.blockSpentCoinsCore? headers.length b.txs.val) =
    rule.2.check (_, b, v.blockSpentCoinsCore? headers.length b.txs.val)
  rw [hcoins]
  rcases hrule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact decide_eq_decide.mpr (imp_congr_right fun _ => hbip30)
  · exact decide_eq_decide.mpr hinputs
  all_goals rfl

/-- The first rule of `BlockConnects` whose check fails is the same on two
states with the same headers whose coin sets agree at the outpoints the
block's transactions spend and create. -/
theorem connectBlockVerdict_find?_congr (pow : PowParams) (params : ChainParams)
    (headers : List BlockHeader) {u v : UtxoSet} (b : Block)
    (h : ∀ o ∈ txsCoinKeys b.txs.val, u.lookup o = v.lookup o) :
    (blockConnectsRules pow params).find? (fun rule => !rule.2.check (connectInput ⟨headers, u⟩ b))
      = (blockConnectsRules pow params).find?
          (fun rule => !rule.2.check (connectInput ⟨headers, v⟩ b)) :=
  find?_congr_of_mem fun rule hrule => by
    rw [blockConnectsRules_check_congr pow params headers b h rule hrule]

/-- A chain state whose coin set is a hash map: the executable form of
`ChainState`, related to it by `FastChainState.toChainState`. -/
structure FastChainState where
  /-- The headers of the chain, tip-first, the genesis header last. -/
  headers : List BlockHeader
  /-- Core's coin set after the chain's blocks, as a hash map. -/
  coins : CoinMap

namespace FastChainState

/-- The abstraction function: the chain state with the same headers and the
coin set the map abstracts to. -/
def toChainState (s : FastChainState) : ChainState :=
  ⟨s.headers, s.coins.toUtxoSet⟩

/-- The height of the block connected next onto the state: the number of
headers. -/
def height (s : FastChainState) : Nat := s.headers.length

/-- The height of a fast state is the height of its abstraction. -/
theorem height_toChainState (s : FastChainState) : s.toChainState.height = s.height := rfl

/-- The fast state Core starts from: the genesis header alone and an empty
coin map. -/
def genesis (params : ChainParams) : FastChainState :=
  ⟨[params.genesis.header], ∅⟩

/-- The fast genesis state abstracts to `ChainState.genesis`. -/
theorem toChainState_genesis (params : ChainParams) :
    (genesis params).toChainState = ChainState.genesis params := by
  simp [toChainState, genesis, ChainState.genesis, CoinMap.toUtxoSet_empty]

end FastChainState

/-- Run the rules of `BlockConnects` on a fast state: `connectBlockVerdict`
on the state with the coin set restricted to the outpoints the block spends
and creates, and on success the successor's entries at those outpoints
written back into the map. -/
def fastConnectBlockVerdict (pow : PowParams) (params : ChainParams) (s : FastChainState)
    (b : Block) : Except String FastChainState :=
  let keys := txsCoinKeys b.txs.val
  (connectBlockVerdict pow params ⟨s.headers, s.coins.restrict keys⟩ b).map
    fun next => ⟨next.headers, s.coins.writeBack keys next.utxos⟩

/-- Connect a block onto a fast state: the successor when the block connects,
and `none` otherwise. -/
def fastConnectBlock (pow : PowParams) (params : ChainParams) (s : FastChainState)
    (b : Block) : Option FastChainState :=
  (fastConnectBlockVerdict pow params s b).toOption

/-- Connect a list of blocks onto a fast state in order, failing at the first
that does not connect. -/
def fastConnectBlocks (pow : PowParams) (params : ChainParams) (s : FastChainState)
    (blocks : List Block) : Option FastChainState :=
  blocks.foldlM (fastConnectBlock pow params) s

/-- The fast verdict on a block, with its successor state mapped through the
abstraction, is `connectBlockVerdict` on the abstraction: the same rule name
when the block fails, and the same successor state when it connects. -/
theorem fastConnectBlockVerdict_toChainState (pow : PowParams) (params : ChainParams)
    (s : FastChainState) (b : Block) :
    (fastConnectBlockVerdict pow params s b).map FastChainState.toChainState
      = connectBlockVerdict pow params s.toChainState b := by
  have hagree : ∀ o ∈ txsCoinKeys b.txs.val,
      (s.coins.restrict (txsCoinKeys b.txs.val)).lookup o = s.coins.toUtxoSet.lookup o :=
    fun o ho => by simp only [CoinMap.lookup_restrict, ho, ↓reduceIte, CoinMap.lookup_toUtxoSet]
  unfold fastConnectBlockVerdict connectBlockVerdict FastChainState.toChainState
  dsimp only
  rw [connectBlockVerdict_find?_congr pow params s.headers b hagree]
  cases (blockConnectsRules pow params).find?
      (fun rule => !rule.2.check (connectInput ⟨s.headers, s.coins.toUtxoSet⟩ b)) with
  | some rule => rfl
  | none =>
    simp only [Except.map, ChainState.successor, ChainState.height, ChainState.mk.injEq,
      Except.ok.injEq, true_and]
    refine Finmap.ext_lookup fun o => ?_
    rw [CoinMap.lookup_toUtxoSet, CoinMap.getElem?_writeBack]
    split_ifs with ho
    · exact UtxoSet.lookup_applyTxsCore_congr _ (hagree o ho)
    · rw [UtxoSet.lookup_applyTxsCore_of_notMem ho, CoinMap.lookup_toUtxoSet]

/-- Connecting a block onto a fast state, with the result mapped through the
abstraction, is `connectBlock` on the abstraction. -/
theorem fastConnectBlock_toChainState (pow : PowParams) (params : ChainParams)
    (s : FastChainState) (b : Block) :
    (fastConnectBlock pow params s b).map FastChainState.toChainState
      = connectBlock pow params s.toChainState b := by
  unfold fastConnectBlock connectBlock
  rw [← fastConnectBlockVerdict_toChainState]
  cases fastConnectBlockVerdict pow params s b <;> rfl

/-- Connecting a list of blocks onto a fast state, with the result mapped
through the abstraction, is `connectBlocks` on the abstraction. -/
theorem fastConnectBlocks_toChainState (pow : PowParams) (params : ChainParams) :
    ∀ (s : FastChainState) (blocks : List Block),
      (fastConnectBlocks pow params s blocks).map FastChainState.toChainState
        = connectBlocks pow params s.toChainState blocks
  | s, [] => rfl
  | s, b :: blocks => by
    unfold fastConnectBlocks connectBlocks
    rw [List.foldlM_cons, List.foldlM_cons, ← fastConnectBlock_toChainState]
    cases fastConnectBlock pow params s b with
    | none => rfl
    | some next => exact fastConnectBlocks_toChainState pow params next blocks

end Consensus

end BtcLean
