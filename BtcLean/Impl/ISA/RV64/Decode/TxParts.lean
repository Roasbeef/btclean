import BtcLean.Impl.ISA.BlockRules.Sizes
import BtcLean.Impl.ISA.RV64.Decode.RecordTakes
import BtcLean.Impl.ISA.RV64.Parse.TxPlan

/-!
  # The parts of an encoded transaction

  Checked claims:

  * `tx_of_parts`: the bytes that btcd reads one after the other encode a transaction.
  * `parts_of_tx`: every encoded transaction with inputs has these parts.
  * `witnesses_few`: a witness has at most as many items as the input has bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockRules
open BtcLean.Serialize

/-- The result of the count and the flag. If the first count `n` is not zero, it is the number of
inputs. Otherwise the flag 1 and the number of inputs follow. -/
def Flagged (n : UInt64) (bs : List UInt8) (b : Word) (c : UInt64) (rest : List UInt8) : Prop :=
  (n ≠ 0 ∧ b = 0#64 ∧ c = n ∧ rest = bs) ∨
    (n = 0 ∧ b = 1#64 ∧ ∃ t, bs = 0x01 :: t ∧ CompactSize.decode t = some (c, rest))

/-- The parts behind the number of inputs `c`. The flag `b` says whether there are witnesses.
Then one of them must have an item. -/
def TxParts (b : Word) (c : UInt64) (bs : List UInt8) (ins : List TxIn) (outs : CountedList TxOut)
    (wits : List WitnessStack) (lock : UInt32) (rest : List UInt8) : Prop :=
  ∃ r₁ r₂ r₃, decodeElems c.toNat bs = some (ins, r₁) ∧ Codec.decode r₁ = some (outs, r₂) ∧
    (b = 0#64 ∧ wits = List.replicate ins.length ⟨[], by simp⟩ ∧ r₃ = r₂ ∨
      b ≠ 0#64 ∧ decodeElems ins.length r₂ = some (wits, r₃) ∧ ∃ w ∈ wits, w.NonEmpty) ∧
    Codec.decode r₃ = some (lock, rest)

variable {bs t r r' rest : List UInt8} {n c : UInt64} {b : Word} {v lock : UInt32} {tx : Tx}
  {ins : List TxIn} {outs : CountedList TxOut} {wits : List WitnessStack}

/-- The count and the flag have one result. -/
theorem Flagged.same {b' : Word} {c' : UInt64} (h : Flagged n bs b c r)
    (h' : Flagged n bs b' c' r') :
    b = b' ∧ c = c' ∧ r = r' := by
  rcases h with ⟨some, rfl, rfl, rfl⟩ | ⟨none, rfl, t, rfl, count⟩ <;>
    rcases h' with ⟨some', rfl, rfl, rfl⟩ | ⟨none', rfl, t', eq, count'⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact absurd none' some
  · exact absurd none some'
  · cases eq
    rw [count] at count'
    cases count'
    exact ⟨rfl, rfl, rfl⟩

/-- A vector is its count and its records. -/
theorem counted_yes {α : Type} [Codec α] {xs : List α} (count : CompactSize.decode bs = some (n, r))
    (items : decodeElems n.toNat r = some (xs, rest)) : ∃ ys : CountedList α, ys.val = xs ∧
      Codec.decode bs = some (ys, rest) := by
  have small : xs.length < 2 ^ 64 := by
    rw [decodeElems_length _ _ _ _ items]
    exact n.toNat_lt
  refine ⟨⟨xs, small⟩, rfl, ?_⟩
  rw [counted_found count, items, Option.bind_some, CountedList.ofList?_eq_some small]
  rfl

/-- The parts of a vector. -/
theorem counted_parts {α : Type} [Codec α] {ys : CountedList α}
    (h : Codec.decode bs = some (ys, rest)) : ∃ n r, CompactSize.decode bs = some (n, r) ∧
      decodeElems n.toNat r = some (ys.val, rest) := by
  rcases count : CompactSize.decode bs with _ | ⟨n, r⟩
  · rw [counted_empty count] at h
    cases h
  · refine ⟨n, r, rfl, ?_⟩
    rw [counted_found count] at h
    rcases items : decodeElems (α := α) n.toNat r with _ | ⟨xs, r'⟩
    · rw [items] at h
      cases h
    · have small : xs.length < 2 ^ 64 := by
        rw [decodeElems_length _ _ _ _ items]
        exact n.toNat_lt
      rw [items, Option.bind_some, CountedList.ofList?_eq_some small] at h
      cases h
      rfl

/-- The count zero is one byte. -/
theorem count_zero (h : CompactSize.decode t = some (0, r)) : t = 0x00 :: r :=
  CompactSize.decode_canonical _ _ _ h

/-- The bytes that btcd reads one after the other encode a transaction. -/
theorem tx_of_parts (one : Codec.decode bs = some (v, t))
    (two : CompactSize.decode t = some (n, r)) (three : Flagged n r b c r')
    (four : TxParts b c r' ins outs wits lock rest) : ∃ tx : Tx,
      Codec.decode bs = some (tx, rest) ∧ slots tx ≠ [] ∧ (slots tx).map (·.input) = ins ∧
      (slots tx).map (·.witness) = wits ∧ tx.body.outputs = outs ∧ tx.body.version = v ∧
      tx.body.lockTime = lock := by
  obtain ⟨r₁, r₂, r₃, inputs, outputs, last, locked⟩ := four
  rw [Parse.tx_some one]
  rcases three with ⟨some, rfl, rfl, rfl⟩ | ⟨rfl, rfl, t', rfl, count⟩
  · obtain ⟨-, rfl, rfl⟩ | ⟨no, -⟩ := last
    swap
    · exact absurd rfl no
    obtain ⟨xs, rfl, whole⟩ := counted_yes two inputs
    have full : xs.val ≠ [] := by
      intro none
      have size := decodeElems_length _ _ _ _ inputs
      rw [none, List.length_nil] at size
      exact some (UInt64.toNat_inj.mp size.symm)
    refine ⟨.legacy ⟨v, xs, outs, lock⟩ full, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · rw [Parse.rest_legacy whole full, outputs, Option.bind_some, locked]
      rfl
    · simpa [slots] using full
    · simp [slots, Function.comp_def]
    · simp [slots, Function.comp_def]
  · obtain ⟨no, -⟩ | ⟨-, items, found⟩ := last
    · cases no
    obtain rfl := count_zero two
    obtain ⟨xs, rfl, whole⟩ := counted_yes count inputs
    have size := decodeElems_length _ _ _ _ items
    have back := segwitInputs_zipInputs xs wits size
    have back' := segwitWitnesses_zipInputs xs wits size
    have found' : ∃ input, input ∈ (zipInputs xs wits).val ∧ input.witness.NonEmpty := by
      obtain ⟨w, mem, some⟩ := found
      rw [← back'] at mem
      obtain ⟨x, at_, rfl⟩ := List.mem_map.mp mem
      exact ⟨x, at_, some⟩
    refine ⟨.segwit v (zipInputs xs wits) outs lock found', ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · change decodeSegwit v t' = _
      rw [Parse.segwit_all whole outputs items, locked, Option.bind_some, dite_eq_left found']
    · obtain ⟨x, at_, -⟩ := found'
      exact List.ne_nil_of_mem at_
    · exact congrArg Subtype.val back
    · exact back'

/-- Every encoded transaction with inputs has these parts. -/
theorem parts_of_tx (found : Codec.decode bs = some (tx, rest)) (full : slots tx ≠ []) :
    ∃ v t n r b c r' ins outs wits lock, Codec.decode (α := UInt32) bs = some (v, t) ∧
      CompactSize.decode t = some (n, r) ∧ Flagged n r b c r' ∧
      TxParts b c r' ins outs wits lock rest := by
  rcases one : Codec.decode (α := UInt32) bs with _ | ⟨v, t⟩
  · rw [Parse.tx_none one] at found
    cases found
  rw [Parse.tx_some one] at found
  rcases two : CompactSize.decode t with _ | ⟨n, r⟩
  · rw [Parse.rest_none (counted_empty two)] at found
    cases found
  by_cases zero : n = 0
  · subst zero
    obtain rfl := count_zero two
    rcases r with _ | ⟨k, t'⟩
    · cases found
    by_cases empty : k = 0
    · subst empty
      change decodeEmpty v t' = _ at found
      rcases locked : Codec.decode (α := UInt32) t' with _ | ⟨lock, r₁⟩ <;>
        rw [decodeEmpty, Option.bind_eq_bind, locked] at found <;> cases found
      exact absurd rfl full
    by_cases flag : k = 1
    swap
    · rw [Parse.rest_flag empty flag] at found
      cases found
    subst flag
    change decodeSegwit v t' = _ at found
    rcases inputs : Codec.decode (α := CountedList TxIn) t' with _ | ⟨xs, r₁⟩
    · rw [Parse.segwit_inputs inputs] at found
      cases found
    rcases outputs : Codec.decode (α := CountedList TxOut) r₁ with _ | ⟨ys, r₂⟩
    · rw [Parse.segwit_outputs inputs outputs] at found
      cases found
    rcases items : decodeElems (α := WitnessStack) xs.val.length r₂ with _ | ⟨ws, r₃⟩
    · rw [Parse.segwit_witness inputs outputs items] at found
      cases found
    rw [Parse.segwit_all inputs outputs items] at found
    rcases locked : Codec.decode (α := UInt32) r₃ with _ | ⟨lock, r₄⟩
    · rw [locked] at found
      cases found
    rw [locked, Option.bind_some] at found
    split at found
    swap
    · cases found
    rename_i witness
    cases found
    obtain ⟨c, r', count, rows⟩ := counted_parts inputs
    refine ⟨v, _, 0, _, 1#64, c, r', xs.val, ys, ws, lock, rfl, two,
      .inr ⟨rfl, rfl, t', rfl, count⟩,
      r₁, r₂, r₃, rows, outputs, .inr ⟨by decide, items, ?_⟩, locked⟩
    obtain ⟨x, mem, some⟩ := witness
    rw [← segwitWitnesses_zipInputs xs ws (decodeElems_length _ _ _ _ items)]
    exact ⟨_, List.mem_map_of_mem mem, some⟩
  rcases inputs : Codec.decode (α := CountedList TxIn) t with _ | ⟨xs, r₁⟩
  · rw [Parse.rest_none inputs] at found
    cases found
  obtain ⟨c, r', count, rows⟩ := counted_parts inputs
  rw [two] at count
  cases count
  have some : xs.val ≠ [] := by
    intro none
    have size := decodeElems_length _ _ _ _ rows
    rw [none, List.length_nil] at size
    exact zero (UInt64.toNat_inj.mp size.symm)
  rw [Parse.rest_legacy inputs some] at found
  rcases outputs : Codec.decode (α := CountedList TxOut) r₁ with _ | ⟨ys, r₂⟩
  · rw [outputs] at found
    cases found
  rw [outputs, Option.bind_some] at found
  rcases locked : Codec.decode (α := UInt32) r₂ with _ | ⟨lock, r₃⟩
  · rw [locked] at found
    cases found
  rw [locked] at found
  cases found
  exact ⟨v, t, n, _, 0#64, n, _, xs.val, ys, _, lock, rfl, two, .inl ⟨zero, rfl, rfl, rfl⟩,
    r₁, r₂, r₂, rows, outputs, .inl ⟨rfl, rfl, rfl⟩, locked⟩

/-- A list of byte strings is no longer than its encoding. -/
private theorem items_length (xs : List (CountedList UInt8)) :
    xs.length ≤ (encodeElems xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := item_encoded x
    rw [encodeElems, List.length_append, List.length_cons]
    omega

/-- A witness is no longer than the encoding of all witnesses. -/
private theorem witness_length {w : WitnessStack} (mem : w ∈ wits) :
    w.val.length ≤ (encodeElems wits).length := by
  induction wits with
  | nil => cases mem
  | cons x xs ih =>
    rw [encodeElems, List.length_append]
    rcases List.mem_cons.mp mem with rfl | mem
    · have := items_length w.val
      change _ ≤ (CompactSize.encode (UInt64.ofNat w.val.length) ++ encodeElems w.val).length + _
      rw [List.length_append]
      omega
    · have := ih mem
      omega

/-- A witness has at most as many items as the input has bytes. -/
theorem witnesses_few {k : Nat} (h : decodeElems k bs = some (wits, rest)) :
    ∀ w ∈ wits, w.val.length ≤ bs.length := by
  intro w mem
  rw [decodeElems_canonical _ _ _ _ h, List.length_append]
  exact (witness_length mem).trans (Nat.le_add_right _ _)

end BtcLean.Impl.ISA.RV64.Decode
