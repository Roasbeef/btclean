import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The hashes that btcd's processOrphans still has to handle

  The function keeps a slice with pointers to the hashes of the blocks that it has accepted.

  Checked claims:
  * `HashQueue.pop`: the slice behind its first element.
  * `HashQueue.push`: a new hash behind the last one, in the same array.
  * `HashQueue.move`: the slice in a new array.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The slice at `p` with room for `cap` elements points to the hashes `Ks`. -/
structure HashQueue (G : Program) (S : Given) (m : Memory) (p : Word) (cap : Nat)
    (Ks : List Hash256) : Prop where
  /-- They fit. -/
  le : Ks.length ≤ cap
  /-- The array is small. -/
  small : cap < 2 ^ 24
  /-- The program may write it. -/
  own : Owned G.p.readable G.p.writable 8 (p, 8 * cap)
  /-- Each element points to a hash that no function changes. -/
  items : ∀ (i : Nat) (K : Hash256), Ks[i]? = some K →
    Text G S (readLE m (p + BitVec.ofNat 64 (8 * i)) 8) K.bytes

variable {G : Program} {S S' : Given} {m heap : Memory} {p p' h : Word} {cap n i : Nat}
  {K : Hash256} {Ks : List Hash256}

/-- Copied bytes read the same. -/
theorem copy_read {dst src : Word} {w : Nat} (h : Copy m heap dst src w) :
    readLE heap dst w = readLE m src w := by
  induction w with
  | zero => rfl
  | succ n ih =>
    simp only [readLE]
    rw [ih fun i lt => h i (by omega), h n (by omega)]

/-- An element of the array is a part of it. -/
theorem element_part (p : Word) (small : cap < 2 ^ 24) (lt : i < cap) :
    Part (p + BitVec.ofNat 64 (8 * i), 8) (p, 8 * cap) := by
  have := Part.at_ (s := (p, 8 * cap)) (BitVec.ofNat 64 (8 * i)) 8 (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change 8 * i + 8 ≤ 8 * cap
    omega)
  exact this

/-- More inputs keep the slice. -/
theorem HashQueue.lift (q : HashQueue G S m p cap Ks) (e : Extends S S') :
    HashQueue G S' m p cap Ks :=
  { q with items := fun i K at_ => e.text (q.items i K at_) }

/-- Writes outside the array keep the slice. -/
theorem HashQueue.same (q : HashQueue G S m p cap Ks) (same : Same (p, 8 * cap) m heap) :
    HashQueue G S heap p cap Ks :=
  { q with
    items := fun i K at_ => by
      have lt : i < cap := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 q.le
      rw [same.read (element_part p q.small lt)]
      exact q.items i K at_ }

/-- The slice behind the first element. It starts at the next element, if there is one. -/
theorem HashQueue.pop (q : HashQueue G S m p cap (K :: Ks))
    (same : Same (p + 8#64, 8 * (cap - 1)) m heap) :
    HashQueue G S heap (p + if cap - 1 = 0 then 0#64 else 8#64) (cap - 1) Ks := by
  have le : Ks.length + 1 ≤ cap := q.le
  have small := q.small
  split
  next last =>
    have empty : Ks = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst empty
    rw [BitVec.add_zero, last]
    exact ⟨le_rfl, by omega, owned_prefix (k := 0) (al := 8) q.own (by omega) (by decide),
      fun i K at_ => by simp at at_⟩
  next more =>
    have part : Part (p + 8#64, 8 * (cap - 1)) (p, 8 * cap) := by
      have := Part.at_ (s := (p, 8 * cap)) 8#64 (8 * (cap - 1)) (by
        change 8 + 8 * (cap - 1) ≤ 8 * cap
        omega)
      exact this
    have aligned : (p + 8#64).toNat % 8 = 0 := by
      have := q.own.aligned
      change p.toNat % 8 = 0 at this
      rw [BitVec.toNat_add]
      have : (8#64).toNat = 8 := rfl
      omega
    have own : Owned G.p.readable G.p.writable 8 (p + 8#64, 8 * (cap - 1)) :=
      ⟨⟨aligned, q.own.read.field 8 (8 * (cap - 1)) (by change 8 + _ ≤ 8 * cap; omega)⟩,
        q.own.write.field 8 (8 * (cap - 1)) (by change 8 + _ ≤ 8 * cap; omega)⟩
    refine ⟨by omega, by omega, own, fun i K' at_ => ?_⟩
    have lt : i < cap - 1 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 (by omega)
    have eq : p + 8#64 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, show 8 * (i + 1) = 8 + 8 * i by omega, BitVec.ofNat_add]
    have inside : Part (p + 8#64 + BitVec.ofNat 64 (8 * i), 8)
        (p + 8#64, 8 * (cap - 1)) :=
      element_part _ (by omega) lt
    rw [same.read inside, eq]
    exact q.items (i + 1) K' (by rwa [List.getElem?_cons_succ])

/-- A new hash behind the last one. -/
theorem HashQueue.push (q : HashQueue G S m p cap Ks) (room : Ks.length < cap)
    (word : readLE heap (p + BitVec.ofNat 64 (8 * Ks.length)) 8 = h)
    (same : Same (p, 8 * Ks.length) m heap) (text : Text G S h K.bytes) :
    HashQueue G S heap p cap (Ks ++ [K]) := by
  have small := q.small
  refine ⟨by rw [List.length_append]; exact room, small, q.own, fun i K' at_ => ?_⟩
  rcases lt_trichotomy i Ks.length with lt | eq | gt
  · rw [List.getElem?_append_left lt] at at_
    rw [same.read (element_part p (by omega) lt)]
    exact q.items i K' at_
  · rw [List.getElem?_append_right eq.ge, eq, Nat.sub_self] at at_
    obtain rfl : K = K' := Option.some.inj at_
    rw [eq, word]
    exact text
  · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)] at at_
    cases at_

/-- The slice moves to a new array that has the old elements. -/
theorem HashQueue.move (q : HashQueue G S m p cap Ks) {cap' : Nat}
    (le : Ks.length ≤ cap') (small : cap' < 2 ^ 24)
    (own : Owned G.p.readable G.p.writable 8 (p', 8 * cap'))
    (copy : Copy m heap p' p (8 * Ks.length)) : HashQueue G S heap p' cap' Ks := by
  refine ⟨le, small, own, fun i K at_ => ?_⟩
  have lt : i < Ks.length := (List.getElem?_eq_some_iff.mp at_).1
  have word : readLE heap (p' + BitVec.ofNat 64 (8 * i)) 8 =
      readLE m (p + BitVec.ofNat 64 (8 * i)) 8 := by
    have part : Copy m heap (p' + BitVec.ofNat 64 (8 * i)) (p + BitVec.ofNat 64 (8 * i)) 8 :=
      fun j low => by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact copy (8 * i + j) (by omega)
    exact copy_read part
  rw [word]
  exact q.items i K at_

end BtcLean.Impl.ISA.RV64.Chain
