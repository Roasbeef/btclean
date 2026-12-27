import BtcLean.Impl.ISA.RV64.Parse.ReadCompact
import BtcLean.Serialize.CountedList

/-!
  # Reading several values one after the other

  Checked claims:
  * `Progress.step`: one more value is read.
  * `Progress.stuck`: a refused value means that the whole list is refused.
  * `Progress.finish`: after the last value the decoder of the specification
    gives the list.
  * `counted_none`, `counted_some`: the decoder of a counted list starts with
    the size that Core reads, because a larger size needs more bytes than a
    message has.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Serialize

variable {α : Type} [Codec α] {n k w : Nat} {bs rest t : List UInt8} {xs : List α} {x : α}

/-- The values `xs` are read, and `k` of the `n` values are left. Each value took
at least `w` bytes. -/
structure Progress (w n : Nat) (bs : List UInt8) (xs : List α) (k : Nat)
    (rest : List UInt8) : Prop where
  /-- The number of values. -/
  count : xs.length + k = n
  /-- The decoder has to do the same with the remaining bytes. -/
  same : decodeElems (α := α) n bs = (decodeElems k rest).map fun y => (xs ++ y.1, y.2)
  /-- The bytes that were taken. -/
  less : rest.length + w * xs.length ≤ bs.length

/-- Nothing is read yet. -/
theorem Progress.start : Progress (α := α) w n bs [] n bs :=
  ⟨by simp, by simp, by simp⟩

/-- One more value. -/
theorem Progress.step (h : Progress w n bs xs (k + 1) rest)
    (one : Codec.decode rest = some (x, t)) (took : t.length + w ≤ rest.length) :
    Progress w n bs (xs ++ [x]) k t := by
  obtain ⟨count, same, less⟩ := h
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [same, decodeElems, Option.bind_eq_bind, one, Option.bind_some]
    cases more : decodeElems (α := α) k t <;> simp [more]
  · rw [List.length_append, List.length_singleton, Nat.mul_succ]
    omega

/-- The decoder refuses a value. -/
theorem Progress.stuck (h : Progress w n bs xs (k + 1) rest)
    (one : Codec.decode (α := α) rest = none) : decodeElems (α := α) n bs = none := by
  rw [h.same, decodeElems, Option.bind_eq_bind, one]
  rfl

/-- All values are read. -/
theorem Progress.finish (h : Progress w n bs xs 0 rest) :
    decodeElems n bs = some (xs, rest) := by
  rw [h.same, decodeElems]
  simp

/-- Every value takes a byte. -/
theorem elems_short (took : ∀ x : α, Codec.encode x ≠ [])
    (h : decodeElems n bs = some (xs, rest)) : n + rest.length ≤ bs.length := by
  obtain rfl := decodeElems_length n bs xs rest h
  obtain rfl := decodeElems_canonical _ bs xs rest h
  clear h
  induction xs with
  | nil => simp [encodeElems]
  | cons x xs ih =>
    have := List.length_pos_iff.mpr (took x)
    simp only [encodeElems, List.length_append, List.length_cons] at ih ⊢
    omega

/-- Core refuses the size. -/
theorem counted_none (took : ∀ x : α, Codec.encode x ≠ []) (small : bs.length ≤ sizeLimit)
    (h : readSize bs = none) : Codec.decode (α := CountedList α) bs = none := by
  change decodeCountedList bs = none
  rw [decodeCountedList]
  simp only [readSize, Option.filter_eq_none_iff, decide_eq_true_eq, Nat.not_le] at h
  cases size : CompactSize.decode bs with
  | none => rfl
  | some y =>
    obtain ⟨n, t⟩ := y
    have large : sizeLimit < n.toNat := h (n, t) size
    have shorter := congrArg List.length (CompactSize.decode_canonical _ _ _ size)
    rw [List.length_append] at shorter
    cases all : decodeElems (α := α) n.toNat t with
    | none => simp [all]
    | some z =>
      have := elems_short took all
      omega

/-- The rest of a counted list whose size Core accepts. -/
theorem counted_some {n : UInt64} (h : readSize bs = some (n, t)) :
    Codec.decode (α := CountedList α) bs =
      (decodeElems n.toNat t).bind fun y => (CountedList.ofList? y.1).map (·, y.2) := by
  change decodeCountedList bs = _
  simp only [readSize, Option.filter_eq_some_iff] at h
  rw [decodeCountedList, h.1]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1
  funext y
  cases CountedList.ofList? y.1 <;> rfl

/-- The finished list. -/
theorem counted_done {n : UInt64} (h : readSize bs = some (n, t))
    (all : decodeElems n.toNat t = some (xs, rest)) :
    ∃ y : CountedList α, y.val = xs ∧ Codec.decode bs = some (y, rest) := by
  have small : xs.length < 2 ^ 64 := by
    rw [decodeElems_length _ _ _ _ all]
    exact n.toNat_lt
  refine ⟨⟨xs, small⟩, rfl, ?_⟩
  rw [counted_some h, all, Option.bind_some, CountedList.ofList?_eq_some small]
  rfl

end BtcLean.Impl.ISA.RV64.Parse
