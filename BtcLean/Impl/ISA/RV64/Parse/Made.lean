import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Parse.RowLayout

/-!
  # Objects that a reader has built on RV64

  A record of an input, an output or a vector has a fixed size, and its long
  parts are in blocks of the allocator. Core moves records: a growing vector
  copies them to a larger block, and the constructor of a transaction takes
  over the vectors of its argument. `Made` says that a record can be moved. A
  copy of the first `k` bytes of the record represents the same value, as long
  as the blocks stay unchanged.

  Checked claims:
  * `Made.now`: the record represents the value where it is.
  * `Made.move`: so does a copy of the record.
  * `Made.since`: the record survives every step that leaves the bytes alone.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Chain Wide

/-- The bytes of a record that matter have arrived at `b`. -/
def Moved (live : Nat → Prop) (step : Nat) (m out : Memory) (b a : Word) : Prop :=
  ∀ i < step, live i → out (b + word i) = m (a + word i)

/-- The record at `a` represents `x`, and its long parts are outside the set
`far`. -/
def Made {p : Permissions} {α : Type} (H : Heap (Data p)) (L : RowLayout α) (far : Word → Prop)
    (a : Word) (x : α) (m : Memory) : Prop :=
  L.extra (fun i => m (a + word i)) ∧
  ∃ parts : Word → Prop, (∀ y, parts y → H.taken m y ∧ ¬far y) ∧
    ∀ b out, Shown p.readable 8 (b, L.step) → Moved L.core L.step m out b a →
      (∀ y, parts y → out y = m y) →
      L.holds (shut p fun y => parts y ∨ Hits (b, L.step) y) b x out

variable {p : Permissions} {α : Type} {H : Heap (Data p)} {L : RowLayout α} {c n : Nat}
  {far set : Word → Prop} {a b d : Word} {x : α} {m heap out : Memory}
  {S gone : List (Word × Nat)} {live : Nat → Prop}

/-- A copy of the whole record. -/
theorem Moved.copy (h : Copy m heap b a n) : Moved live n m heap b a := fun i lt _ => h i lt

/-- Two moves in a row. -/
theorem Moved.trans (h : Moved live n heap out b d) (k : Moved live n m heap d a) :
    Moved live n m out b a := fun i lt own => (h i lt own).trans (k i lt own)

/-- A field without padding has arrived. -/
theorem Moved.field (h : Moved live n m heap b a) (o k : Nat) (fit : o + k ≤ n)
    (all : ∀ i, o ≤ i → i < o + k → live i) :
    readLE heap (b + word o) k = readLE m (a + word o) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have byte := h (o + k) (by omega) (all _ (by omega) (by omega))
    rw [readLE, readLE, ih (by omega) fun i low high => all i low (by omega)]
    refine congrArg (fun c : BitVec 8 =>
      readLE m (a + word o) k ||| (c.zeroExtend 64 <<< (8 * k))) ?_
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte

/-- The bytes of a field without padding have arrived. -/
theorem Moved.spells {bytes : List UInt8} (h : Moved live n m heap b a) (o : Nat)
    (fit : o + bytes.length ≤ n) (all : ∀ i, o ≤ i → i < o + bytes.length → live i)
    (k : Spells (a + word o) bytes m) : Spells (b + word o) bytes heap := fun i lt => by
  have byte := h (o + i) (by omega) (all _ (by omega) (by omega))
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte
  exact byte.trans (k i lt)

/-- The record represents the value where it is. -/
theorem Made.now (h : Made H L far a x m) (shown : Shown p.readable 8 (a, L.step)) :
    ∃ parts : Word → Prop, (∀ y, parts y → H.taken m y ∧ ¬far y) ∧
      L.holds (shut p fun y => parts y ∨ Hits (a, L.step) y) a x m := by
  obtain ⟨extra, parts, fresh, all⟩ := h
  exact ⟨parts, fresh, all a m shown (fun _ _ _ => rfl) fun _ _ => rfl⟩

/-- A copy of the record represents the same value. The step in between may
have returned blocks, but not those of the record. -/
theorem Made.move (h : Made H L far a x m) (moved : Moved L.live L.step m heap b a)
    (same : ∀ y, H.taken m y → ¬far y → heap y = m y ∧ H.taken heap y) :
    Made H L far b x heap := by
  obtain ⟨extra, parts, fresh, all⟩ := h
  refine ⟨L.moves (fun i lt own => moved i lt own) extra, parts, fun y mem =>
    ⟨(same y (fresh y mem).1 (fresh y mem).2).2, (fresh y mem).2⟩,
    fun b' out shown moved' keep =>
      all b' out shown (moved'.trans fun i lt own => moved i lt (L.within own)) fun y mem => ?_⟩
  exact (keep y mem).trans (same y (fresh y mem).1 (fresh y mem).2).1

/-- A smaller set to avoid. -/
theorem Made.away (h : Made H L far a x m) (sub : ∀ y, set y → far y) :
    Made H L set a x m := by
  obtain ⟨extra, parts, fresh, all⟩ := h
  exact ⟨extra, parts, fun y mem => ⟨(fresh y mem).1, fun own => (fresh y mem).2 (sub y own)⟩, all⟩

/-- A larger set to avoid, if no byte of the difference is in use. -/
theorem Made.avoid (h : Made H L far a x m)
    (sub : ∀ y, set y → far y ∨ ¬H.taken m y) : Made H L set a x m := by
  obtain ⟨extra, parts, fresh, all⟩ := h
  refine ⟨extra, parts, fun y mem => ⟨(fresh y mem).1, fun own => ?_⟩, all⟩
  rcases sub y own with own | free
  · exact (fresh y mem).2 own
  · exact free (fresh y mem).1

/-- The record survives every step that leaves its bytes alone. -/
theorem Made.since (h : Made H L far a x m) (move : Since H gone S c m heap)
    (inside : ∀ q ∈ gone ++ S, ∀ y, Hits q y → far y) (kept : Moved L.live L.step m heap a a) :
    Made H L far a x heap :=
  h.move kept fun y own free => move.keeps y own fun q mem => Nat.not_lt.mp fun hit =>
    free (inside q mem y hit)

end BtcLean.Impl.ISA.RV64.Parse
