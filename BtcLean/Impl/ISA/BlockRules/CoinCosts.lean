import BtcLean.Impl.ISA.BlockRules.CoinSigOps

/-!
  # What btcd's GetSigOpCost returns

  btcd counts the signature operations of a block before it checks that the inputs have coins. So
  the view can lack a coin. For a missing coin `GetSigOpCost` returns zero if script hashes count,
  and an error if only witnesses count.

  Checked claims:
  * `scriptCost_add`: the cost of the scripts and that of the witnesses are the whole cost.
  * `CoinTable.costOf_eq`: btcd returns the cost if the view has the coins.
  * `CoinTable.cost_small`: the cost is far below the limit of 64-bit numbers.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Script

variable {t : CoinTable} {flags : Flags} {tx : Tx} {xs : List SegwitInput}

instance : Decidable (t.HasCoins xs) := inferInstanceAs (Decidable (∀ i ∈ xs, _))

/-- The part of the cost for the scripts. -/
def CoinTable.scriptCost (t : CoinTable) (flags : Flags) (tx : Tx) : Nat :=
  (tx.legacySigOpCount + if flags.p2sh then if tx.Coinbase then 0 else t.hashSum (slots tx) else 0)
    * 4

/-- The part of the cost for the witnesses. -/
def CoinTable.witnessCost? (t : CoinTable) (flags : Flags) (tx : Tx) : Option Nat :=
  if tx.Coinbase ∨ flags.witness = false then some 0
  else if t.HasCoins (slots tx) then some (t.witnessSum flags (slots tx)) else none

/-- The result of `GetSigOpCost`. There is none if the function returns an error. -/
def CoinTable.costOf? (t : CoinTable) (flags : Flags) (tx : Tx) : Option Nat :=
  if flags.p2sh ∧ ¬(tx.Coinbase ∨ t.HasCoins (slots tx)) then some 0
  else (t.witnessCost? flags tx).map (t.scriptCost flags tx + ·)

/-- Witnesses cost nothing before the deployment. -/
theorem CoinTable.witnessSum_off (off : flags.witness = false) : t.witnessSum flags xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold CoinTable.witnessSum CoinTable.coinSum at ih ⊢
    rw [List.map_cons, List.sum_cons, ih]
    cases coinOf (t.entry x.input.prevout) with
    | none => rfl
    | some c => simp [countWitnessSigOps, off]

/-- The two parts are the whole cost. -/
theorem CoinTable.scriptCost_add (have_ : tx.Coinbase ∨ t.HasCoins (slots tx)) :
    (t.witnessCost? flags tx).map (t.scriptCost flags tx + ·) = some (t.sigOpCost flags tx) := by
  unfold scriptCost sigOpCost witnessCost?
  by_cases first : tx.Coinbase
  · simp [first]
  · have coins := have_.resolve_left first
    cases on : flags.witness
    · cases hash : flags.p2sh
      · simp [first, witnessSum_off on]
      · simp only [first, witnessSum_off on, or_true, ite_true, ite_false, Option.map_some,
          Option.some.injEq]
        omega
    · cases hash : flags.p2sh
      · simp [first, coins]
      · simp only [first, coins, Bool.true_eq_false, or_self, ite_true, ite_false,
          Option.map_some, Option.some.injEq]
        omega

/-- btcd returns the cost if the view has the coins. -/
theorem CoinTable.costOf_eq (have_ : tx.Coinbase ∨ t.HasCoins (slots tx)) :
    t.costOf? flags tx = some (t.sigOpCost flags tx) := by
  rw [costOf?, ite_eq_right fun no => no.2 have_, scriptCost_add have_]

/-- One witness counts at most twenty operations for each byte of its items. -/
theorem witness_low {sig key : List UInt8} {items : List (List UInt8)}
    (short : ∀ item ∈ items, item.length < 2 ^ 31) :
    countWitnessSigOps flags sig key items ≤ 20 * 2 ^ 31 := by
  have each (version : Nat) (program : List UInt8) :
      witnessSigOps version program items ≤ 20 * 2 ^ 31 := by
    unfold witnessSigOps
    split
    · split
      · decide
      · split
        · split
          · next item last =>
            have := sigOpCount_le_length true item
            have := short item (List.mem_of_getLast? last)
            omega
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    · exact Nat.zero_le _
  unfold countWitnessSigOps
  repeat' split
  all_goals first | exact Nat.zero_le _ | exact each _ _

/-- The cost is far below the limit of 64-bit numbers. -/
theorem CoinTable.cost_small {c : Nat} (at_ : t.costOf? flags tx = some c)
    (small : tx.strippedSize < 2 ^ 31) (few : tx.body.inputs.val.length < 2 ^ 24)
    (short : ∀ x ∈ slots tx, ∀ item ∈ x.witness.val, item.val.length < 2 ^ 31) :
    c < 2 ^ 62 := by
  have scripts : t.scriptCost flags tx ≤ 160 * tx.strippedSize := by
    have one := sigOps_le_size tx
    have two := t.hash_small tx
    unfold scriptCost
    split
    · split <;> omega
    · omega
  have sum (xs : List SegwitInput)
      (short : ∀ x ∈ xs, ∀ item ∈ x.witness.val, item.val.length < 2 ^ 31) :
      t.witnessSum flags xs ≤ 20 * 2 ^ 31 * xs.length := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have rest := ih fun y mem => short y (.tail _ mem)
      have one : ((coinOf (t.entry x.input.prevout)).map fun c =>
          countWitnessSigOps flags x.input.scriptSig.code.val c.output.scriptPubKey.code.val
            (x.witness.val.map (·.val))).getD 0 ≤ 20 * 2 ^ 31 := by
        cases coinOf (t.entry x.input.prevout) with
        | none => exact Nat.zero_le _
        | some c =>
          refine witness_low fun item mem => ?_
          obtain ⟨y, one, rfl⟩ := List.mem_map.mp mem
          exact short x (.head _) y one
      unfold witnessSum coinSum at rest ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons] at rest ⊢
      omega
  have witnesses := sum (slots tx) short
  rw [slots_length] at witnesses
  unfold costOf? at at_
  split at at_
  · cases at_
    decide
  · obtain ⟨w, which, rfl⟩ := Option.map_eq_some_iff.mp at_
    unfold witnessCost? at which
    split at which
    · cases which
      omega
    · split at which
      · cases which
        omega
      · cases which

end BtcLean.Impl.ISA.BlockRules
