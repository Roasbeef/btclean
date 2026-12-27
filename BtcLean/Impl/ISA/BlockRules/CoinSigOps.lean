import BtcLean.Impl.ISA.BlockRules.BodyCheck
import BtcLean.Impl.ISA.BlockRules.CoinLoad
import BtcLean.Script.SigOps.Transaction

/-!
  # The signature operations of a transaction over btcd's view

  btcd looks up the coin of each input in its view and adds what the input costs. The consensus
  model gets a list of the spent coins.

  Checked claims:
  * `last_short`: the last push of a script is not longer than the script.
  * `CoinTable.hash_small`: the count for the script hashes of a transaction is small.
  * `CoinTable.sigOpCost_eq`: btcd's sum is the cost of the consensus model.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Script

/-- The sum of what these inputs cost. An input without a coin costs nothing. -/
def CoinTable.coinSum (t : CoinTable) (f : List UInt8 → Coin → List (List UInt8) → Nat)
    (xs : List SegwitInput) : Nat :=
  (xs.map fun i => ((coinOf (t.entry i.input.prevout)).map fun c =>
    f i.input.scriptSig.code.val c (i.witness.val.map (·.val))).getD 0).sum

/-- The view has a coin for each of these inputs. -/
def CoinTable.HasCoins (t : CoinTable) (xs : List SegwitInput) : Prop :=
  ∀ i ∈ xs, (coinOf (t.entry i.input.prevout)).isSome

/-- The count of `CountP2SHSigOps` for these inputs. -/
def CoinTable.hashSum (t : CoinTable) (xs : List SegwitInput) : Nat :=
  t.coinSum (fun sig c _ => inputPayToScriptHashSigOps sig c) xs

/-- The count of `GetWitnessSigOpCount` for these inputs. -/
def CoinTable.witnessSum (t : CoinTable) (flags : Flags) (xs : List SegwitInput) : Nat :=
  t.coinSum (fun sig c w => countWitnessSigOps flags sig c.output.scriptPubKey.code.val w) xs

/-- The cost of a transaction whose coins are in the view. -/
def CoinTable.sigOpCost (t : CoinTable) (flags : Flags) (tx : Tx) : Nat :=
  tx.legacySigOpCount * 4 + if tx.Coinbase then 0
    else (if flags.p2sh then t.hashSum (slots tx) * 4 else 0) + t.witnessSum flags (slots tx)

variable {t : CoinTable} {f : List UInt8 → Coin → List (List UInt8) → Nat} {tx : Tx}
  {i : SegwitInput} {xs : List SegwitInput}

/-- One more input. -/
theorem CoinTable.coinSum_cons {c : Coin} (at_ : coinOf (t.entry i.input.prevout) = some c) :
    t.coinSum f (i :: xs) =
      f i.input.scriptSig.code.val c (i.witness.val.map (·.val)) + t.coinSum f xs := by
  rw [coinSum, List.map_cons, List.sum_cons, at_]
  rfl

/-- The last push is not longer than the script. -/
theorem last_short {script last data : List UInt8}
    (at_ : pushOnlyLastData script last = some data) :
    data.length ≤ max last.length script.length := by
  induction script using isPushOnly.induct generalizing last with
  | case1 =>
    rw [pushOnlyLastData, Option.some.injEq] at at_
    rw [at_]
    exact Nat.le_max_left _ _
  | case2 op tail read =>
    rw [pushOnlyLastData] at at_
    split at at_ <;> simp_all
  | case3 op tail tok rest read ih =>
    have size := (Token.read_consumes read).2.2.2
    have less : rest.length < (op :: tail).length := Token.read_progress read
    unfold Token.byteSize at size
    by_cases push : op.toNat ≤ 0x60
    · rw [pushOnlyLastData_of_read_some read push] at at_
      have := ih at_
      omega
    · rw [pushOnlyLastData] at at_
      split at at_
      · cases at_
      · rw [ite_eq_right push] at at_
        cases at_

/-- One input counts at most twenty operations for each byte of its script. -/
theorem hash_low (sig : List UInt8) (c : Coin) :
    inputPayToScriptHashSigOps sig c ≤ 20 * sig.length := by
  unfold inputPayToScriptHashSigOps
  dsimp only
  split
  · next kind =>
    rw [payToScriptHashSigOpCount, ite_eq_left kind]
    cases last : pushOnlyLastData sig [] with
    | none => exact Nat.zero_le _
    | some redeem =>
      have one := sigOpCount_le_length true redeem
      have two := last_short last
      rw [List.length_nil, Nat.zero_max] at two
      dsimp only
      omega
  · exact Nat.zero_le _

/-- The count for the script hashes of a transaction is small. -/
theorem CoinTable.hash_small (t : CoinTable) (tx : Tx) :
    t.hashSum (slots tx) ≤ 20 * tx.strippedSize := by
  have each (xs : List SegwitInput) :
      t.hashSum xs ≤ 20 * (xs.map fun s => inputSize s.input).sum := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      unfold hashSum coinSum at ih ⊢
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have one : ((coinOf (t.entry x.input.prevout)).map fun c =>
          inputPayToScriptHashSigOps x.input.scriptSig.code.val c).getD 0 ≤
          20 * inputSize x.input := by
        cases coinOf (t.entry x.input.prevout) with
        | none => exact Nat.zero_le _
        | some c =>
          refine (hash_low _ c).trans ?_
          simp only [inputSize, textSize]
          omega
      omega
  have all := each (slots tx)
  rw [strippedSize_eq_sum]
  omega

/-- The witness of an input. -/
theorem slots_witness {i : Nat} (lt : i < (slots tx).length) :
    tx.inputWitness i = (slots tx)[i].witness.val.map (·.val) := by
  cases tx with
  | legacy => simp [Tx.inputWitness, slots]
  | empty => simp [slots] at lt
  | segwit =>
    simp only [slots] at lt ⊢
    simp [Tx.inputWitness, lt]

/-- The sum over the inputs is that of the consensus model. -/
theorem CoinTable.coinSum_eq {coins : List Coin}
    (same : tx.body.spends.map (fun o => coinOf (t.entry o)) = coins.map some) :
    t.coinSum f (slots tx) = tx.sumOverInputs f coins := by
  unfold coinSum Tx.sumOverInputs
  congr 1
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, List.length_range, slots_length]
  · intro i lt lt'
    rw [List.length_map] at lt
    have size := lt
    rw [slots_length] at size
    have input : (slots tx)[i].input = tx.body.inputs.val[i] := by
      have := congrArg (·[i]?) (slots_inputs tx)
      simpa [lt, size] using this
    have coin := congrArg (·[i]?) same
    simp only [TxBody.spends, List.map_map, List.getElem?_map, List.getElem?_eq_getElem size,
      Option.map_some, Function.comp_apply] at coin
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem size, input,
      slots_witness lt]
    cases at_ : coins[i]? with
    | none => rw [at_] at coin; cases coin
    | some c =>
      rw [at_, Option.map_some, Option.some.injEq] at coin
      rw [coin]
      rfl

/-- btcd's cost is the cost of the consensus model. -/
theorem CoinTable.sigOpCost_eq {coins : List Coin} {flags : Flags}
    (same : tx.body.spends.map (fun o => coinOf (t.entry o)) = coins.map some) :
    t.sigOpCost flags tx = tx.sigOpCost flags coins := by
  unfold sigOpCost Tx.sigOpCost hashSum witnessSum Tx.witnessSigOpCount
    Tx.payToScriptHashSigOpCount
  rw [coinSum_eq same, coinSum_eq same]
  by_cases first : tx.Coinbase
  · simp [first, Consensus.witnessScaleFactor]
  · simp [first, Consensus.witnessScaleFactor]

end BtcLean.Impl.ISA.BlockRules
