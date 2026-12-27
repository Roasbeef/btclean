import BtcLean.Impl.ISA.RV64.Parse.Made

/-!
  # Vectors that a reader has built on RV64

  Checked claims:
  * `made_vector`: finished records in a row and a header are a finished
    vector.
  * `AllMade.push`, `AllMade.since`, `AllMade.move`: one more record, a step
    that leaves the records alone, and a move to a larger block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {α : Type} {H : Heap (Data p)} {L : RowLayout α} {c n step : Nat}
  {far set : Word → Prop} {a b d h : Word} {x : α} {xs : List α} {m heap out : Memory}
  {S gone : List (Word × Nat)} {row : Word → α → Memory → Prop}

/-- A vector is a header of 24 bytes. The reader of a finished vector looks at
the first 16. -/
def vectorLayout (L : RowLayout α) : RowLayout (List α) where
  holds p a xs m := VectorAt p (L.holds p) L.step a xs m
  step := 24
  live i := i < 16
  mono t h := t.vector (fun _ _ => L.mono t) h

/-- The records from `b` on represent the values `xs`. -/
def AllMade (H : Heap (Data p)) (L : RowLayout α) (far : Word → Prop) (b : Word) (xs : List α)
    (m : Memory) : Prop :=
  ∀ i, ∀ lt : i < xs.length, Made H L far (b + BitVec.ofNat 64 (L.step * i)) xs[i] m

/-- No records. -/
theorem AllMade.nil : AllMade H L far b [] m := fun _ lt => absurd lt (Nat.not_lt_zero _)

/-- One more record. -/
theorem AllMade.push (h : AllMade H L far b xs m)
    (new : Made H L far (b + BitVec.ofNat 64 (L.step * xs.length)) x m) :
    AllMade H L far b (xs ++ [x]) m := fun i lt => by
  rcases Nat.lt_or_ge i xs.length with low | high
  · rw [List.getElem_append_left low]
    exact h i low
  · obtain rfl : i = xs.length := by simp at lt; omega
    simpa using new

/-- A smaller set to avoid. -/
theorem AllMade.away (h : AllMade H L far b xs m) (sub : ∀ y, set y → far y) :
    AllMade H L set b xs m := fun i lt => (h i lt).away sub

/-- A larger set to avoid, if no byte of the difference is in use. -/
theorem AllMade.avoid (h : AllMade H L far b xs m) (sub : ∀ y, set y → far y ∨ ¬H.taken m y) :
    AllMade H L set b xs m := fun i lt => (h i lt).avoid sub

/-- The records of a slice. -/
theorem copy_row {i : Nat} (lt : i < n) (copy : Copy m heap a b (step * n)) :
    Copy m heap (a + BitVec.ofNat 64 (step * i)) (b + BitVec.ofNat 64 (step * i)) step :=
  copy_slice copy (by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt)

/-- The records survive every step that leaves them alone. -/
theorem AllMade.since (h : AllMade H L far b xs m) (move : Since H gone S c m heap)
    (inside : ∀ q ∈ gone ++ S, ∀ y, Hits q y → far y)
    (copy : Copy m heap b b (L.step * xs.length)) : AllMade H L far b xs heap := fun i lt =>
  (h i lt).since move inside (.copy (copy_row lt copy))

/-- The records after a move to the block at `d`. -/
theorem AllMade.move (h : AllMade H L far b xs m) (moved : ∀ i < xs.length,
      Moved L.live L.step m heap (d + BitVec.ofNat 64 (L.step * i))
        (b + BitVec.ofNat 64 (L.step * i)))
    (same : ∀ y, H.taken m y → ¬far y → heap y = m y ∧ H.taken heap y) :
    AllMade H L far d xs heap := fun i lt => (h i lt).move (moved i lt) same

/-- Records in a row, from the single ones. -/
theorem rows_of (each : ∀ i, ∀ lt : i < xs.length, row (a + BitVec.ofNat 64 (step * i)) xs[i] m) :
    Rows p row step a xs m := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    have first := each 0 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero] at first
    refine ⟨first, ih fun i lt => ?_⟩
    have := each (i + 1) (by simpa using lt)
    rwa [Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- A part of a readable range that starts at a multiple of eight. -/
theorem shown_row {i : Nat} (shown : Shown p.readable 8 (b, step * n)) (lt : i < n)
    (eight : step % 8 = 0) : Shown p.readable 8 (b + BitVec.ofNat 64 (step * i), step) := by
  have fit : step * i + step ≤ step * n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  refine ⟨?_, (shown_slice shown fit).read⟩
  have low := shown.aligned
  have times : step * i % 8 = 0 := by rw [Nat.mul_mod, eight, Nat.zero_mul, Nat.zero_mod]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at low ⊢
  omega

/-- The program may use a record. -/
theorem owned_row {i : Nat} (owned : Owned p.readable p.writable 8 (b, step * n)) (lt : i < n)
    (eight : step % 8 = 0) :
    Owned p.readable p.writable 8 (b + BitVec.ofNat 64 (step * i), step) :=
  ⟨shown_row owned.toShown lt eight, (owned_slice owned (by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt)).write⟩

/-- A header and finished records are a finished vector. -/
theorem made_vector (eight : L.step % 8 = 0) (first : readLE m h 8 = b)
    (last : readLE m (h + 8#64) 8 = b + BitVec.ofNat 64 (L.step * xs.length))
    (rows : AllMade H L far b xs m) (room : b.toNat + L.step * xs.length < 2 ^ 63)
    (shown : Shown p.readable 8 (b, L.step * xs.length))
    (own : H.Owned m b (L.step * xs.length))
    (new : ∀ y, Hits (b, L.step * xs.length) y → ¬far y) :
    Made H (vectorLayout L) far h xs m := by
  choose extra parts fresh all using rows
  refine ⟨trivial, fun y => Hits (b, L.step * xs.length) y ∨ ∃ i lt, parts i lt y, ?_,
    fun a out record moved keep => ?_⟩
  · rintro y (hit | ⟨i, lt, mem⟩)
    · exact ⟨own.hit (r := (b, L.step * xs.length)) hit, new y hit⟩
    · exact fresh i lt y mem
  · have live (i : Nat) (lt : i < 16) : (vectorLayout L).core i := lt
    have first' := moved.field 0 8 (by change 0 + 8 ≤ 24; decide) fun i _ lt =>
      live i (by omega)
    have last' := moved.field 8 8 (by change 8 + 8 ≤ 24; decide) fun i _ lt =>
      live i (by omega)
    simp only [word, BitVec.add_zero] at first'
    refine ⟨shut_given record fun _ => .inr, b, first'.trans first, last'.trans last, room,
      rows_of fun i lt => ?_⟩
    refine L.mono (shut_tighter ?_) (all i lt _ out (shown_row shown lt eight)
      (.copy (copy_row lt fun j low => keep _ (.inl (hits_offset low))))
      fun y mem => keep y (.inr ⟨i, lt, mem⟩))
    rintro y (mem | hit)
    · exact .inl (.inr ⟨i, lt, mem⟩)
    · exact .inl (.inl (part_slice (by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ lt) y hit))

end BtcLean.Impl.ISA.RV64.Parse
