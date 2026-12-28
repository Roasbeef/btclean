import BtcLean.Consensus.BlockCoreView

/-!
  # Disconnecting a block

  Bitcoin Core v28.0's `DisconnectBlock` (`src/validation.cpp`) takes the last block out of
  the coin set again. It walks the transactions from the last to the first. For each one it
  spends the outputs that `AddCoins` created, and then it gives back the coins that the
  transaction spent, from the undo data, in reverse order (`ApplyTxInUndo`). A flag says if
  the set was as expected. It is false when an output was missing or different, or when a
  restored coin replaces one.

  Core skips the check of the outputs for two old coinbase transactions whose outputs a later
  block has replaced. `exempt` stands for that case.

  Checked claims:

  * `UtxoSet.disconnectTxs_applyTxsCore`: connecting transactions and then disconnecting them
    gives the old set, and the flag is true. The conditions are those that block validation
    checks.
-/

namespace BtcLean

/-- Take out one output of a transaction, the pair `entry`. The flag stays true if the set
held exactly that coin, or if the transaction is exempt. -/
def UtxoSet.removeOutput (exempt : Bool) (view : UtxoSet × Bool) (entry : OutPoint × Coin) :
    UtxoSet × Bool :=
  (view.1.erase entry.1, view.2 && (exempt || decide (view.1.lookup entry.1 = some entry.2)))

/-- Give back one spent coin, the pair `entry`, as `ApplyTxInUndo` does. `AddCoin` leaves
out a coin with an unspendable script. The flag stays true if no coin was there. -/
def UtxoSet.restoreCoin (view : UtxoSet × Bool) (entry : OutPoint × Coin) : UtxoSet × Bool :=
  (if entry.2.isSpendable then view.1.insert entry.1 entry.2 else view.1,
    view.2 && decide (view.1.lookup entry.1 = none))

/-- The outputs of a transaction that `AddCoins` puts into the set. -/
def Tx.coreOutputs (tx : Tx) (height : Nat) : List (OutPoint × Coin) :=
  (tx.body.creates.map fun entry =>
    (entry.1, (⟨entry.2, tx.blockProvenance height⟩ : Coin))).filter fun entry =>
      entry.2.isSpendable

/-- Disconnect one transaction. `coins` are the coins that it spent, in the order of its
inputs. It is empty for the coinbase. -/
def UtxoSet.disconnectTx (height : Nat) (exempt : Bool) (entry : Tx × List Coin)
    (view : UtxoSet × Bool) : UtxoSet × Bool :=
  (entry.1.body.spends.zip entry.2).reverse.foldl UtxoSet.restoreCoin
    ((entry.1.coreOutputs height).foldl
      (UtxoSet.removeOutput (exempt && decide entry.1.Coinbase)) view)

/-- Disconnect the transactions of a block, the last one first. Each transaction comes with
the coins that it spent. The result is the new set and the flag. -/
def UtxoSet.disconnectTxs (view : UtxoSet) (height : Nat) (exempt : Bool)
    (entries : List (Tx × List Coin)) : UtxoSet × Bool :=
  entries.foldr (UtxoSet.disconnectTx height exempt) (view, true)

/-- Erasing a key undoes its insert before those of other keys. -/
theorem UtxoSet.erase_create_cons (view : UtxoSet) {o : OutPoint} {c : Coin}
    {coins : List (OutPoint × Coin)} (nodup : (coins.map Prod.fst).Nodup)
    (out : o ∉ coins.map Prod.fst) (gone : o ∉ view) :
    (view.create ((o, c) :: coins)).erase o = view.create coins := by
  change (UtxoSet.create (view.insert o c) coins).erase o = _
  refine Finmap.ext_lookup fun x => ?_
  by_cases same : x = o
  · subst same
    rw [Finmap.lookup_erase, UtxoSet.lookup_create_of_notMem out]
    exact (Finmap.lookup_eq_none.mpr gone).symm
  · rw [Finmap.lookup_erase_ne same]
    by_cases mem : x ∈ coins.map Prod.fst
    · obtain ⟨⟨k, d⟩, here, rfl⟩ := List.mem_map.mp mem
      exact (UtxoSet.lookup_create_of_mem nodup here).trans
        (UtxoSet.lookup_create_of_mem nodup here).symm
    · rw [UtxoSet.lookup_create_of_notMem mem, UtxoSet.lookup_create_of_notMem mem,
        Finmap.lookup_insert_of_ne _ same]

/-- Taking out the outputs that were put into the set gives the set from before. -/
private theorem removeOutput_create (exempt : Bool) {coins : List (OutPoint × Coin)} :
    ∀ (view : UtxoSet), (coins.map Prod.fst).Nodup → (∀ o ∈ coins.map Prod.fst, o ∉ view) →
      coins.foldl (UtxoSet.removeOutput exempt) (view.create coins, true) = (view, true) := by
  induction coins with
  | nil => intro view _ _; rfl
  | cons entry rest ih =>
    obtain ⟨o, c⟩ := entry
    intro view nodup gone
    obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
    have found : (view.create ((o, c) :: rest)).lookup o = some c :=
      UtxoSet.lookup_create_of_mem (coins := (o, c) :: rest)
        (List.nodup_cons.mpr ⟨out, nodup⟩ : (o :: rest.map Prod.fst).Nodup) (.head _)
    have step : UtxoSet.removeOutput exempt (view.create ((o, c) :: rest), true) (o, c) =
        (view.create rest, true) := by
      simp only [UtxoSet.removeOutput, found, decide_true, Bool.or_true, Bool.and_true,
        UtxoSet.erase_create_cons view nodup out (gone o (.head _))]
    rw [List.foldl_cons, step]
    exact ih view nodup fun x mem => gone x (.tail _ mem)

/-- Giving back the coins that are not in the set puts them into the set. -/
theorem UtxoSet.restoreCoin_missing {coins : List (OutPoint × Coin)} :
    ∀ (view : UtxoSet), (coins.map Prod.fst).Nodup → (∀ o ∈ coins.map Prod.fst, o ∉ view) →
      (∀ e ∈ coins, e.2.isSpendable = true) →
      coins.foldl UtxoSet.restoreCoin (view, true) = (view.create coins, true) := by
  induction coins with
  | nil => intro view _ _ _; rfl
  | cons entry rest ih =>
    obtain ⟨o, c⟩ := entry
    intro view nodup gone live
    obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
    have step : UtxoSet.restoreCoin (view, true) (o, c) = (view.insert o c, true) := by
      simp [UtxoSet.restoreCoin, live _ (.head _),
        Finmap.lookup_eq_none.mpr (gone o (.head _))]
    rw [List.foldl_cons, step]
    refine ih (view.insert o c) nodup (fun x mem inside => ?_) fun e mem => live e (.tail _ mem)
    rcases Finmap.mem_insert.mp inside with rfl | inside
    · exact out mem
    · exact gone x (.tail _ mem) inside

/-- The keys of the outputs that go into the set are distinct. -/
theorem Tx.coreOutputs_nodup (tx : Tx) (height : Nat)
    (small : tx.body.outputs.val.length ≤ 2 ^ 32) :
    ((tx.coreOutputs height).map Prod.fst).Nodup := by
  have all := TxBody.creates_keys_nodup tx.body small
  rw [← TxBody.creates_stamped_keys tx.body (tx.blockProvenance height)] at all
  exact all.sublist (List.filter_sublist.map _)

/-- The outputs from the index `o` on that `AddCoins` puts into the set. -/
def Tx.coreOutputsFrom (tx : Tx) (height o : Nat) : List (OutPoint × Coin) :=
  ((tx.body.creates.drop o).map fun entry =>
    (entry.1, (⟨entry.2, tx.blockProvenance height⟩ : Coin))).filter fun entry =>
      entry.2.isSpendable

theorem Tx.coreOutputsFrom_zero (tx : Tx) (height : Nat) :
    tx.coreOutputsFrom height 0 = tx.coreOutputs height := rfl

theorem Tx.coreOutputsFrom_of_le (tx : Tx) (height : Nat) {o : Nat}
    (le : tx.body.outputs.val.length ≤ o) : tx.coreOutputsFrom height o = [] := by
  have short : tx.body.creates.length ≤ o := by simpa [TxBody.creates] using le
  simp [Tx.coreOutputsFrom, List.drop_eq_nil_of_le short]

/-- The step from the index `o` to the next one. -/
theorem Tx.coreOutputsFrom_cons (tx : Tx) (height : Nat) {o : Nat}
    (lt : o < tx.body.outputs.val.length) :
    tx.coreOutputsFrom height o =
      if (⟨tx.body.outputs.val[o], tx.blockProvenance height⟩ : Coin).isSpendable then
        (⟨tx.body.txid, UInt32.ofNat o⟩,
          ⟨tx.body.outputs.val[o], tx.blockProvenance height⟩) :: tx.coreOutputsFrom height (o + 1)
      else tx.coreOutputsFrom height (o + 1) := by
  have short : o < tx.body.creates.length := by simpa [TxBody.creates] using lt
  have here : tx.body.creates[o] = (⟨tx.body.txid, UInt32.ofNat o⟩, tx.body.outputs.val[o]) := by
    simp [TxBody.creates]
  unfold Tx.coreOutputsFrom
  rw [List.drop_eq_getElem_cons short, here, List.map_cons, List.filter_cons]

/-- The keys from the index `o` on are distinct. -/
theorem Tx.coreOutputsFrom_nodup (tx : Tx) (height o : Nat)
    (small : tx.body.outputs.val.length ≤ 2 ^ 32) :
    ((tx.coreOutputsFrom height o).map Prod.fst).Nodup :=
  (tx.coreOutputs_nodup height small).sublist
    ((((List.drop_sublist o _).map _).filter _).map _)

/-- A key from the index `o` on is a key of the outputs. -/
theorem Tx.coreOutputsFrom_keys (tx : Tx) (height o : Nat) {x : OutPoint}
    (mem : x ∈ (tx.coreOutputsFrom height o).map Prod.fst) :
    x ∈ (tx.coreOutputs height).map Prod.fst :=
  ((((List.drop_sublist o _).map _).filter _).map _).subset mem

/-- Disconnecting a transaction after connecting it gives the old set. -/
private theorem disconnectTx_applyCore {view : UtxoSet} {tx : Tx} {coins : List Coin}
    {height : Nat} (exempt : Bool) (found : tx.inputCoins? view = some coins)
    (self : UtxoSet.FilteredOf view view)
    (fresh : ∀ o ∈ (tx.coreOutputs height).map Prod.fst, o ∉ view.spend tx.body.spends)
    (small : tx.body.outputs.val.length ≤ 2 ^ 32) (nodup : tx.body.spends.Nodup)
    (null : tx.Coinbase → ∀ o ∈ tx.body.spends, o ∉ view) :
    UtxoSet.disconnectTx height exempt (tx, coins)
      (view.applyCore (tx.blockProvenance height) tx.body, true) = (view, true) := by
  have removed : (tx.coreOutputs height).foldl
      (UtxoSet.removeOutput (exempt && decide tx.Coinbase))
      (view.applyCore (tx.blockProvenance height) tx.body, true) =
      (view.spend tx.body.spends, true) :=
    removeOutput_create _ _ (Tx.coreOutputs_nodup tx height small) fresh
  unfold UtxoSet.disconnectTx
  rw [removed]
  unfold Tx.inputCoins? at found
  split at found
  · rename_i coinbase
    obtain rfl := Option.some.inj found
    rw [List.zip_nil_right]
    refine Prod.ext (Finmap.ext_lookup fun x => ?_) rfl
    change (view.spend tx.body.spends).lookup x = view.lookup x
    by_cases mem : x ∈ tx.body.spends
    · rw [UtxoSet.lookup_spend_of_mem mem]
      exact (Finmap.lookup_eq_none.mpr (null coinbase x mem)).symm
    · exact UtxoSet.lookup_spend_of_notMem mem
  · have pairs : ∀ {l : List OutPoint} {cs : List Coin}, l.mapM view.lookup = some cs →
        (l.zip cs).map Prod.fst = l ∧ ∀ e ∈ l.zip cs, view.lookup e.1 = some e.2 := by
      intro l
      induction l with
      | nil => intro cs h; simp at h; simp
      | cons o l ih =>
        intro cs h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h
        obtain ⟨c, at_, cs', rest, rfl⟩ := h
        obtain ⟨keys, all⟩ := ih rest
        exact ⟨congrArg (o :: ·) keys, List.forall_mem_cons.mpr ⟨at_, all⟩⟩
    obtain ⟨keys, all⟩ := pairs found
    set entries := tx.body.spends.zip coins with def_
    have order : (entries.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse, List.nodup_reverse, keys]
      exact nodup
    have gone : ∀ o ∈ entries.reverse.map Prod.fst, o ∉ view.spend tx.body.spends := by
      intro o mem
      rw [List.map_reverse, List.mem_reverse, keys] at mem
      exact Finmap.lookup_eq_none.mp (UtxoSet.lookup_spend_of_mem mem)
    have live : ∀ e ∈ entries.reverse, e.2.isSpendable = true := fun e mem => by
      have at_ := all e (List.mem_reverse.mp mem)
      have same := self e.1
      rw [at_] at same
      exact (Option.filter_eq_some_iff.mp same.symm).2
    rw [UtxoSet.restoreCoin_missing _ order gone live]
    refine Prod.ext (Finmap.ext_lookup fun x => ?_) rfl
    change ((view.spend tx.body.spends).create entries.reverse).lookup x = view.lookup x
    by_cases mem : x ∈ tx.body.spends
    · rw [← keys, ← List.mem_reverse, ← List.map_reverse] at mem
      obtain ⟨⟨k, c⟩, here, rfl⟩ := List.mem_map.mp mem
      rw [UtxoSet.lookup_create_of_mem order here]
      exact (all _ (List.mem_reverse.mp here)).symm
    · rw [UtxoSet.lookup_create_of_notMem, UtxoSet.lookup_spend_of_notMem mem]
      rwa [List.map_reverse, List.mem_reverse, keys]

/-- Connecting transactions and then disconnecting them gives the old set, and the flag
stays true. Each transaction must create outputs that are not unspent, spend each outpoint
once, and the coinbase must name no coin. -/
theorem UtxoSet.disconnectTxs_applyTxsCore {height : Nat} (exempt : Bool) :
    ∀ {view : UtxoSet} {txs : List Tx} {spent : List (List Coin)},
      view.blockSpentCoinsCore? height txs = some spent → UtxoSet.FilteredOf view view →
      (∀ i (hi : i < txs.length), ∀ o ∈ (txs[i].coreOutputs height).map Prod.fst,
        o ∉ (view.applyTxsCore height (txs.take i)).spend txs[i].body.spends) →
      (∀ tx ∈ txs, tx.body.outputs.val.length ≤ 2 ^ 32 ∧ tx.body.spends.Nodup) →
      (∀ i (hi : i < txs.length), txs[i].Coinbase →
        ∀ o ∈ txs[i].body.spends, o ∉ view.applyTxsCore height (txs.take i)) →
      (view.applyTxsCore height txs).disconnectTxs height exempt (txs.zip spent) = (view, true)
  | view, [], spent, found, _, _, _, _ => rfl
  | view, tx :: txs, spent, found, self, fresh, each, null => by
    simp only [UtxoSet.blockSpentCoinsCore?, Option.bind_eq_some_iff, Option.map_eq_some_iff]
      at found
    obtain ⟨coins, here, rest, there, rfl⟩ := found
    have ih := UtxoSet.disconnectTxs_applyTxsCore (height := height) exempt there
      (self.self_applyCore (tx.blockProvenance height) tx.body)
      (fun i hi => fresh (i + 1) (by simp only [List.length_cons]; omega))
      (fun t mem => each t (.tail _ mem))
      (fun i hi => null (i + 1) (by simp only [List.length_cons]; omega))
    have first := each tx (.head _)
    have last := disconnectTx_applyCore exempt here self
      (fresh 0 (by simp)) first.1 first.2 (null 0 (by simp))
    change UtxoSet.disconnectTx height exempt (tx, coins)
      (((view.applyCore (tx.blockProvenance height) tx.body).applyTxsCore height txs).disconnectTxs
        height exempt (txs.zip rest)) = (view, true)
    rw [ih]
    exact last

end BtcLean
