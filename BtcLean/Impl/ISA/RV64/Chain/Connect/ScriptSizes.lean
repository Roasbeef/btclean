import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Counts
import BtcLean.Impl.ISA.RV64.Chain.TransactionSize

/-!
# Bounds for the signature operations of one transaction

Core counts the signature operations with 32 bits. The size of a transaction bounds the counts, for
any coins that it spends.

Checked claims:

* `lastData_length`: the last data of a push-only script is not longer than the script.
* `sum_inputs_le`: a sum over the inputs is at most the sum of bounds for the inputs.
* `redeem_bound`: the script hash count is at most 20 for each byte of the stripped transaction.
* `lastItems_size`: the last items of the witness stacks fit into the transaction.
* `witness_bound`: the witness count is at most 20 for each byte of the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Script
open BtcLean.Serialize (Codec)

variable {tx : Tx} {flags : Flags} {coins : List Coin} {sig data last : List UInt8}

/-- The data of a token and the bytes after it are parts of the script. -/
theorem token_length {op : UInt8} {tail rest : List UInt8} {t : Token}
    (h : Token.read op tail = some (t, rest)) : t.data.length + rest.length ≤ tail.length := by
  have parts := congrArg List.length (Token.read_consumes h).2.1
  rw [List.length_append, List.length_drop] at parts
  omega

/-- The last data of a push-only script is not longer than the script. -/
theorem lastData_length (h : pushOnlyLastData sig last = some data) :
    data.length ≤ sig.length + last.length := by
  induction sig, last using pushOnlyLastData.induct with
  | case1 last =>
    rw [pushOnlyLastData] at h
    obtain rfl := Option.some.inj h
    exact Nat.le_add_left _ _
  | case2 last op tail none =>
    rw [pushOnlyLastData] at h
    split at h <;> simp_all
  | case3 last op tail t rest read push ih =>
    rw [pushOnlyLastData] at h
    split at h
    · simp_all
    · rename_i t' rest' read'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans read'))
      rw [ite_eq_left push] at h
      have := ih h
      have := token_length read
      rw [List.length_cons]
      omega
  | case4 last op tail t rest read push =>
    rw [pushOnlyLastData] at h
    split at h
    · simp_all
    · rename_i t' rest' read'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans read'))
      rw [ite_eq_right push] at h
      cases h

/-- A sum over the inputs is at most the sum of bounds for the inputs. -/
theorem sum_inputs_le {f : List UInt8 → Coin → List (List UInt8) → Nat} {g : Nat → Nat}
    (each : ∀ i, ∀ lt : i < tx.body.inputs.val.length, ∀ coin,
      f tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) ≤ g i) :
    tx.sumOverInputs f coins ≤ ((List.range tx.body.inputs.val.length).map g).sum := by
  unfold Tx.sumOverInputs
  refine List.sum_le_sum fun i mem => ?_
  have lt := List.mem_range.mp mem
  split
  · rename_i input coin at_ _
    rw [List.getElem?_eq_getElem lt] at at_
    obtain rfl := Option.some.inj at_
    exact each i lt coin
  · exact Nat.zero_le _

/-- The scripts of the inputs fit into the stripped transaction. -/
theorem sigs_size : ((List.range tx.body.inputs.val.length).map fun i =>
    ((tx.body.inputs.val[i]?.map fun x => x.scriptSig.code.val.length).getD 0)).sum ≤
      tx.strippedSize := by
  have eq : ((List.range tx.body.inputs.val.length).map fun i =>
      ((tx.body.inputs.val[i]?.map fun x => x.scriptSig.code.val.length).getD 0)) =
        tx.body.inputs.val.map fun x => x.scriptSig.code.val.length := by
    refine List.ext_getElem (by simp) fun i lt _ => ?_
    have lt' : i < tx.body.inputs.val.length := by simpa using lt
    simp [lt']
  have each : ∀ xs : List TxIn, (xs.map fun x => x.scriptSig.code.val.length).sum ≤
      inputsSize xs := by
    intro xs
    unfold inputsSize
    refine List.sum_le_sum fun x _ => ?_
    unfold inputSize packedSize
    omega
  have := each tx.body.inputs.val
  rw [eq, stripped_parts]
  omega

/-- The script hash count is at most 20 for each byte of the stripped transaction. -/
theorem redeem_bound : tx.payToScriptHashSigOpCount coins ≤ 20 * tx.strippedSize := by
  unfold Tx.payToScriptHashSigOpCount
  split
  · exact Nat.zero_le _
  refine (sum_inputs_le (g := fun i => 20 * ((tx.body.inputs.val[i]?.map fun x =>
    x.scriptSig.code.val.length).getD 0)) fun i lt coin => ?_).trans ?_
  · rw [List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
    unfold inputPayToScriptHashSigOps payToScriptHashSigOpCount
    dsimp only
    split
    · split
      · rename_i redeem last
        have := sigOpCount_le_length true redeem
        have := lastData_length last
        rw [List.length_nil] at this
        omega
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · rw [List.sum_map_mul_left]
    exact Nat.mul_le_mul_left _ sigs_size

/-- The number of bytes in the last item of a witness stack. -/
def lastSize (stack : List (List UInt8)) : Nat := (stack.getLast?.getD []).length

/-- The witness count of one input is at most 20 for each byte of the last item, or one. -/
theorem countWitness_le {pubkey : List UInt8} {stack : List (List UInt8)} :
    countWitnessSigOps flags sig pubkey stack ≤ 1 + 20 * lastSize stack := by
  have one (version : Nat) (program : List UInt8) :
      witnessSigOps version program stack ≤ 1 + 20 * lastSize stack := by
    unfold witnessSigOps lastSize
    split
    · split
      · omega
      · split
        · split
          · rename_i script at_
            have := sigOpCount_le_length true script
            rw [at_, Option.getD_some]
            omega
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    · exact Nat.zero_le _
  unfold countWitnessSigOps
  split
  · exact Nat.zero_le _
  · split
    · exact one _ _
    · split
      · split
        · split
          · exact one _ _
          · exact Nat.zero_le _
        · exact Nat.zero_le _
      · exact Nat.zero_le _

/-- The last item of a stack fits into the stack. -/
theorem lastSize_le (stack : List (List UInt8)) : 1 + lastSize stack ≤ stackSize stack := by
  have some : 1 ≤ prefixSize stack.length := by
    unfold prefixSize
    split_ifs <;> decide
  have items : lastSize stack ≤ itemsSize stack := by
    unfold lastSize itemsSize
    cases at_ : stack.getLast? with
    | none => exact Nat.zero_le _
    | some item =>
      have mem := List.mem_of_getLast? at_
      have := List.single_le_sum (l := stack.map fun x => packedSize x.length)
        (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
      unfold packedSize at this
      rw [Option.getD_some]
      unfold packedSize
      omega
  unfold stackSize
  omega

/-- A transaction without witness data has empty witness stacks. -/
theorem empty_stacks (no : tx.isSegWit = false) : ∀ stack ∈ witnessStacks tx, stack = [] := by
  intro stack mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  cases tx with
  | legacy body some => rfl
  | empty version lockTime => rfl
  | segwit version ins outs lockTime some => cases no

/-- The last items of the witness stacks fit into the transaction. -/
theorem lastItems_size : ((witnessStacks tx).map fun stack => 1 + 20 * lastSize stack).sum ≤
    20 * (Codec.encode tx).length := by
  rw [encode_length]
  cases form : tx.isSegWit with
  | true =>
    have : ((witnessStacks tx).map fun stack => 1 + 20 * lastSize stack).sum ≤
        ((witnessStacks tx).map fun stack => 20 * stackSize stack).sum :=
      List.sum_le_sum fun stack _ => by
        have := lastSize_le stack
        omega
    rw [List.sum_map_mul_left] at this
    unfold stacksSize
    rw [ite_eq_left rfl]
    omega
  | false =>
    have ones : ((witnessStacks tx).map fun stack => 1 + 20 * lastSize stack) =
        (witnessStacks tx).map fun _ => 1 := List.map_congr_left fun stack mem => by
      rw [empty_stacks form stack mem]
      rfl
    have each (xs : List TxIn) : xs.length ≤ inputsSize xs := by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons x xs ih =>
        change xs.length + 1 ≤ inputSize x + inputsSize xs
        unfold inputSize
        omega
    have := each tx.body.inputs.val
    rw [ones, List.map_const', List.sum_replicate_nat, Nat.mul_one]
    unfold witnessStacks coreSize
    rw [List.length_map, List.length_range]
    simp only [Bool.false_eq_true, ite_false]
    omega

/-- The witness count is at most 20 for each byte of the transaction. -/
theorem witness_bound : tx.witnessSigOpCount flags coins ≤ 20 * (Codec.encode tx).length := by
  unfold Tx.witnessSigOpCount
  refine (sum_inputs_le (g := fun i => 1 + 20 * lastSize (tx.inputWitness i)) fun i lt coin =>
    countWitness_le).trans ?_
  have := lastItems_size (tx := tx)
  rwa [witnessStacks, List.map_map] at this

end BtcLean.Impl.ISA.RV64.Chain
