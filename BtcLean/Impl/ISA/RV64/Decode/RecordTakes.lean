import BtcLean.Impl.ISA.RV64.Parse.TxTakes

/-!
  # The bytes that one record takes

  Checked claims:

  * `input_takes`: an input takes its script and at least 41 bytes more.
  * `output_takes`: an output takes its script and at least nine bytes more.
  * `item_takes`: a witness item takes at least one byte more.
  * `elems_take`: a sequence takes at least the same number of bytes for each record.
  * `count_takes`: a count takes at least one byte.
  * `counted_found`, `counted_empty`: a vector is its count and its records.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Serialize
open Parse (item_length)

variable {bs rest : List UInt8}

/-- A witness item takes at least one byte more than its own bytes. -/
theorem item_encoded (x : CountedList UInt8) : x.val.length + 1 ≤ (Codec.encode x).length := by
  change _ ≤ (CompactSize.encode (UInt64.ofNat x.val.length) ++ encodeElems x.val).length
  have one := Parse.size_length (UInt64.ofNat x.val.length)
  have two (l : List UInt8) : (encodeElems l).length = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      change (Codec.encode y ++ encodeElems ys).length = _
      rw [List.length_append, ih, List.length_cons, Nat.add_comm]
      rfl
  rw [List.length_append, two]
  omega

/-- A witness item takes at least one byte more than its own bytes. -/
theorem item_takes {x : CountedList UInt8} (h : Codec.decode bs = some (x, rest)) :
    rest.length + x.val.length + 1 ≤ bs.length := by
  have := item_encoded x
  rw [Codec.decode_canonical _ _ _ h, List.length_append]
  omega

/-- An input takes its script and at least 41 bytes more. -/
theorem input_takes {x : TxIn} (h : Codec.decode bs = some (x, rest)) :
    rest.length + x.scriptSig.code.val.length + 41 ≤ bs.length := by
  rw [Codec.decode_canonical _ _ _ h, List.length_append]
  have one := item_encoded x.scriptSig.code
  have two : (Codec.encode x.prevout.txid).length = 32 := x.prevout.txid.property
  change _ ≤ (((Codec.encode x.prevout.txid ++ Codec.encode x.prevout.vout) ++
    (Codec.encode x.scriptSig.code ++ Codec.encode x.sequence))).length + _
  have three : (Codec.encode x.prevout.vout).length = 4 := rfl
  have four : (Codec.encode x.sequence).length = 4 := rfl
  simp only [List.length_append]
  omega

/-- An output takes its script and at least nine bytes more. -/
theorem output_takes {x : TxOut} (h : Codec.decode bs = some (x, rest)) :
    rest.length + x.scriptPubKey.code.val.length + 9 ≤ bs.length := by
  rw [Codec.decode_canonical _ _ _ h, List.length_append]
  have one := item_encoded x.scriptPubKey.code
  change _ ≤ (Codec.encode x.value ++ Codec.encode x.scriptPubKey.code).length + _
  have two : (Codec.encode x.value).length = 8 := rfl
  simp only [List.length_append]
  omega

/-- A sequence takes at least `least` bytes for each record. -/
theorem elems_take {α : Type} [Codec α] {least : Nat}
    (one : ∀ (x : α) t rest, Codec.decode t = some (x, rest) → rest.length + least ≤ t.length)
    {n : Nat} {xs : List α} (h : decodeElems n bs = some (xs, rest)) :
    rest.length + n * least ≤ bs.length := by
  induction n generalizing bs xs with
  | zero =>
    simp only [decodeElems, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2, Nat.zero_mul]
    exact Nat.le_refl _
  | succ n ih =>
    simp only [decodeElems, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨x, t⟩, first, ⟨ys, t'⟩, last, rfl, rfl⟩ := h
    have low := one x _ _ first
    have more := ih last
    dsimp only at low more ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Too few bytes for a sequence. -/
theorem elems_short {α : Type} [Codec α] {least : Nat}
    (one : ∀ (x : α) t rest, Codec.decode t = some (x, rest) → rest.length + least ≤ t.length)
    {n : Nat} (short : bs.length < n * least) : decodeElems (α := α) n bs = none := by
  rcases h : decodeElems (α := α) n bs with _ | ⟨xs, rest⟩
  · rfl
  · have := elems_take one h
    omega

/-- A count takes at least one byte. -/
theorem count_takes {n : UInt64} (h : CompactSize.decode bs = some (n, rest)) :
    rest.length < bs.length := by
  have some := Parse.size_length n
  rw [CompactSize.decode_canonical _ _ _ h, List.length_append]
  omega

/-- A vector is its count and its records. -/
theorem counted_found {α : Type} [Codec α] {n : UInt64}
    (h : CompactSize.decode bs = some (n, rest)) : Codec.decode (α := CountedList α) bs =
      (decodeElems n.toNat rest).bind fun y => (CountedList.ofList? y.1).map (·, y.2) := by
  change decodeCountedList bs = _
  rw [decodeCountedList, h]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1
  funext y
  obtain ⟨xs, t⟩ := y
  dsimp only
  cases CountedList.ofList? xs <;> rfl

/-- There is no vector without a count. -/
theorem counted_empty {α : Type} [Codec α] (h : CompactSize.decode bs = none) :
    Codec.decode (α := CountedList α) bs = none := by
  change decodeCountedList bs = _
  rw [decodeCountedList, h]
  rfl

end BtcLean.Impl.ISA.RV64.Decode
