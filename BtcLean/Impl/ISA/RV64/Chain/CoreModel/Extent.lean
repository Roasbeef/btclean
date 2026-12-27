import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.BlockBytes
import BtcLean.Impl.ISA.RV64.Chain.TransactionSize

/-!
  # The space for a block in the memory of the model

  Core accepts no message with more than 4,000,000 bytes. The objects for such a block
  need at most 31 times as much space.

  Checked claims:
  * `block_extent`: the bound for the data of the transactions of a block.
  * `txCost_le`: the bound for the requests of `CheckBlock`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Wide

variable {α : Type} {R : Word → α → Memory → Prop} {c : Nat}

/-- A record with its data needs at most `31 * f x` bytes. -/
def Coded.Within (k : Coded α R) (f : α → Nat) : Prop :=
  ∀ c x, k.size + (k.body c x).length ≤ 31 * f x

/-- So do all elements of a vector. -/
theorem Coded.Within.vector {k : Coded α R} {f : α → Nat} (h : k.Within f) (c : Nat)
    (xs : List α) : (k.vector.body c xs).length ≤ 31 * (xs.map f).sum := by
  have data (d : Nat) : k.size * xs.length + (bodies k.body d xs).length ≤
      31 * (xs.map f).sum := by
    induction xs generalizing d with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have one := h d x
      have rest := ih (d + (k.body d x).length)
      rw [bodies, List.length_append, List.length_cons, List.map_cons, List.sum_cons,
        Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
  change (heads k.head k.body _ xs ++ bodies k.body _ xs).length ≤ _
  rw [List.length_append, k.heads_length]
  exact data _

private theorem padded_le (x : List UInt8) : (padded x).length ≤ x.length + 7 := by
  simp only [padded, List.length_append, List.length_map, List.length_replicate]
  omega

private theorem prefix_pos (n : Nat) : 1 ≤ prefixSize n := by
  unfold prefixSize
  split_ifs <;> decide

private theorem packed_ge (n : Nat) : n + 1 ≤ packedSize n := by
  have := prefix_pos n
  unfold packedSize
  omega

private theorem item_within : codeItem.Within fun x => packedSize x.length := fun _ x => by
  have := padded_le x
  have := packed_ge x.length
  change 24 + (padded x).length ≤ 31 * packedSize x.length
  omega

private theorem script_le (c : Nat) (x : List UInt8) :
    (codeScript.body c x).length ≤ x.length + 7 := by
  change (if x.length ≤ 28 then [] else padded x).length ≤ _
  split
  · exact Nat.zero_le _
  · exact padded_le x

private theorem input_within :
    codeInput.Within fun x => inputSize x.1 + itemsSize x.2 := fun c x => by
  have := script_le c x.1.scriptSig.code.val
  have := item_within.vector (c + (codeScript.body c x.1.scriptSig.code.val).length) x.2
  have := packed_ge x.1.scriptSig.code.val.length
  change 104 + (codeScript.body c _ ++ codeItem.vector.body _ x.2).length ≤ _
  rw [List.length_append]
  unfold inputSize itemsSize
  dsimp only
  omega

private theorem output_within : codeOutput.Within outputSize := fun c x => by
  have := script_le c x.scriptPubKey.code.val
  have := packed_ge x.scriptPubKey.code.val.length
  change 40 + (codeScript.body c _).length ≤ _
  unfold outputSize
  omega

private theorem sum_split {β : Type} (f : α → Nat) (g : β → Nat) (l : List (α × β)) :
    (l.map fun x => f x.1 + g x.2).sum =
      ((l.map Prod.fst).map f).sum + ((l.map Prod.snd).map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem witness_le (tx : Tx) : ((witnessStacks tx).map itemsSize).sum ≤
    if tx.isSegWit then stacksSize (witnessStacks tx) else 0 := by
  have none (h : ∀ i, tx.inputWitness i = []) : ((witnessStacks tx).map itemsSize).sum = 0 := by
    refine List.sum_eq_zero_iff.mpr fun n mem => ?_
    obtain ⟨w, own, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp own
    rw [h i]
    rfl
  cases tx with
  | legacy => exact (none fun _ => rfl).le
  | empty => exact (none fun _ => rfl).le
  | segwit =>
    simp only [Tx.isSegWit, ite_true, stacksSize]
    exact List.sum_le_sum fun x _ => Nat.le_add_left _ _

private theorem ref_within : codeRef.Within fun tx => (Codec.encode tx).length := fun c tx => by
  have one := input_within.vector (c + 128) (spends tx)
  have two := output_within.vector (c + 128 + (codeInput.vector.body (c + 128) (spends tx)).length)
    tx.body.outputs.val
  rw [sum_split, (spends_split tx).1, (spends_split tx).2] at one
  have three := witness_le tx
  change 16 + (codeTx.head (c + 128) tx ++ (codeInput.vector.body (c + 128) (spends tx) ++
    codeOutput.vector.body (c + 128 + (codeInput.vector.body (c + 128) (spends tx)).length)
      tx.body.outputs.val)).length ≤ 31 * (Codec.encode tx).length
  rw [List.length_append, List.length_append, codeTx.head_length, encode_length]
  change 16 + (128 + _) ≤ _
  have := prefix_pos tx.body.inputs.val.length
  have := prefix_pos tx.body.outputs.val.length
  unfold coreSize inputsSize outputsSize
  split at three <;> rename_i kind
  · rw [ite_eq_left kind]
    omega
  · rw [ite_eq_right kind]
    omega

/-- The data for the transactions of a block. -/
theorem block_extent (b : BtcLean.Block) (c : Nat) :
    (codeRef.vector.body c b.txs.val).length ≤ 31 * b.size := by
  refine (ref_within.vector c b.txs.val).trans (Nat.mul_le_mul_left _ ?_)
  rw [Block.size_eq]
  omega

/-- The requests of `CheckBlock`. -/
theorem txCost_le (b : BtcLean.Block) : CheckBlock.txCost b.txs.val ≤ b.size := by
  rw [Block.size_eq, CheckBlock.txCost]
  refine (List.sum_le_sum (g := fun tx => (Codec.encode tx).length) fun tx _ => ?_).trans (by omega)
  have few : tx.body.inputs.val.length ≤ inputsSize tx.body.inputs.val := by
    have := List.length_le_sum_of_one_le (tx.body.inputs.val.map inputSize) fun n mem => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
      unfold inputSize
      omega
    rwa [List.length_map] at this
  rw [encode_length]
  unfold coreSize
  split <;> omega

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
