import BtcLean.Impl.ISA.RV64.CoreLaxBytes
import BtcLean.Impl.ISA.RV64.CoreRoom
import BtcLean.Impl.ISA.X86.EvalPubKeyDerInput

/-!
  # The compact pair that the lax DER parser fills on RV64

  Checked claims:
  * A copy from the signature puts the significant bytes at the end of a
    slot of 32 bytes.
  * The bytes before and behind the copy keep their values.
  * The reference values are zero unless both integers are below the group
    order.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse
open X86.Eval.PubKey (FieldAt)
open X86.Eval.Strict (octet)

variable {p : Permissions} {m heap : Memory} {data a d : Word} {body x y z b : List UInt8}
  {rs : List (Word × Nat)} {r : Word × Nat} {q n i : Nat}

/-- A signature outside every change keeps its bytes. -/
theorem SigBytes.changes (h : SigBytes p m data body) (keep : Changes rs m heap)
    (gap : Clear rs data body.length) : SigBytes p heap data body := fun i lt =>
  ⟨(h i lt).1, (keep.read (gap.field i 1 (by omega))).trans (h i lt).2⟩

/-- One byte of the signature. -/
theorem SigBytes.byte (h : SigBytes p m data body) (lt : i < body.length) :
    m (data + word i) = body[i].toBitVec := by
  have := (h i lt).2
  rw [Btcd.RiscV.readByte] at this
  have := congrArg BitVec.toNat this
  apply BitVec.eq_of_toNat_eq
  have byte := (m (data + word i)).isLt
  simp only [word, octet, List.getD, List.getElem?_eq_getElem lt, Option.getD_some,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this byte ⊢
  have := body[i].toNat_lt
  simp only [UInt8.toNat_toBitVec]
  omega

/-- The copied bytes are a slice of the signature. -/
theorem SigBytes.copied (h : SigBytes p m data body) (fit : q + n ≤ body.length)
    (same : ∀ i < n, heap (d + word i) = m (data + word q + word i)) :
    FieldAt heap d ((body.drop q).take n) := by
  intro j lt
  have small : j < n := lt_of_lt_of_le lt (List.length_take_le _ _)
  rw [same j small, BitVec.add_assoc, X86.Counts.add, h.byte (by omega)]
  simp

/-- A copy replaces the middle part of a field. -/
theorem overwrite (pre : FieldAt m a (x ++ y ++ z)) (new : FieldAt heap (a + word x.length) b)
    (size : b.length = y.length) (keep : Changes [(a + word x.length, b.length), r] m heap)
    (away : Apart r (a, x.length + y.length + z.length))
    (small : x.length + y.length + z.length < 2 ^ 63) : FieldAt heap a (x ++ b ++ z) := by
  obtain ⟨front, last⟩ := FieldAt.append.mp pre
  obtain ⟨first, -⟩ := FieldAt.append.mp front
  have stay {o k : Nat} (fit : o + k ≤ x.length + y.length + z.length)
      (gap : Apart (a + word x.length, b.length) (a + word o, k)) {j : Nat} (lt : j < k) :
      heap (a + word o + word j) = m (a + word o + word j) := by
    refine keep.byte (Clear.apart (r := (a + word o, k)) fun s mem => ?_) lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact gap
    · refine away.mono_right ?_
      have := Part.at_ (s := (a, x.length + y.length + z.length)) (word o) k (by
        rw [X86.Counts.value (by omega)]; exact fit)
      exact this
  have order {c e k l : Nat} (le : c + k ≤ e) (fit : e + l < 2 ^ 63) :
      Apart (a + word e, l) (a + word c, k) := by
    have := Apart.behind (a := a + word c) (n := l) (k := k) (word (e - c))
      (by rw [X86.Counts.value (by omega)]; omega) (by rw [X86.Counts.value (by omega)]; omega)
    rwa [BitVec.add_assoc, X86.Counts.add, show c + (e - c) = e by omega] at this
  refine FieldAt.append.mpr ⟨FieldAt.append.mpr ⟨fun j lt => ?_, new⟩, fun j lt => ?_⟩
  · have := stay (o := 0) (k := x.length) (by omega) (order (by omega) (by omega)) lt
    rw [show word 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.trans (first j lt)
  · rw [List.length_append, size, ← List.length_append]
    refine (stay ?_ ?_ lt).trans (last j lt)
    · simp
    · exact (order (by simp [size]) (by simp; omega)).symm

/-- The first integer ends at the middle of the cleared pair. -/
theorem first_field (few : b.length ≤ 32)
    (pre : FieldAt m a (List.replicate 64 0)) (new : FieldAt heap (a + word (32 - b.length)) b)
    (keep : Changes [(a + word (32 - b.length), b.length), r] m heap) (away : Apart r (a, 64)) :
    FieldAt heap a (compactField b ++ List.replicate 32 0) := by
  have cut : (List.replicate 64 (0 : UInt8)) =
      List.replicate (32 - b.length) 0 ++ List.replicate b.length 0 ++ List.replicate 32 0 := by
    simp only [List.replicate_append_replicate]
    congr 1
    omega
  rw [cut] at pre
  have := overwrite (r := r) (b := b) pre (by simpa using new) (by simp) (by simpa using keep)
    (by simpa [show 32 - b.length + b.length + 32 = 64 by omega] using away)
    (by simp; omega)
  exact this

/-- The second integer ends at the end of the pair. -/
theorem second_field (few : b.length ≤ 32) (size : x.length = 32)
    (pre : FieldAt m a (x ++ List.replicate 32 0))
    (new : FieldAt heap (a + word (64 - b.length)) b)
    (keep : Changes [(a + word (64 - b.length), b.length), r] m heap) (away : Apart r (a, 64)) :
    FieldAt heap a (x ++ compactField b) := by
  have cut : x ++ List.replicate 32 (0 : UInt8) =
      (x ++ List.replicate (32 - b.length) 0) ++ List.replicate b.length 0 ++ [] := by
    rw [List.append_nil, List.append_assoc, List.replicate_append_replicate]
    congr 2
    omega
  have place : (x ++ List.replicate (32 - b.length) (0 : UInt8)).length = 64 - b.length := by
    simp [size]; omega
  rw [cut] at pre
  have := overwrite (r := r) (b := b) pre (by rwa [place]) (by simp) (by rwa [place])
    (by rw [place]; simpa [show 64 - b.length + b.length = 64 by omega] using away)
    (by rw [place]; simp; omega)
  rwa [List.append_nil, List.append_assoc] at this

/-- The pair from the significant bytes of both integers. -/
theorem laxValues_digits {l r : List UInt8} (one : l.dropWhile (· == 0) = x)
    (two : r.dropWhile (· == 0) = y) :
    Der.laxValues l r = if (x.length ≤ 32 ∧ natOfBytes x < groupOrder) ∧
      (y.length ≤ 32 ∧ natOfBytes y < groupOrder) then (natOfBytes x, natOfBytes y)
      else (0, 0) := by
  subst one two
  unfold Der.laxValues Der.laxScalar
  dsimp only
  by_cases left :
      (l.dropWhile (· == 0)).length ≤ 32 ∧ natOfBytes (l.dropWhile (· == 0)) < groupOrder
  · by_cases right :
        (r.dropWhile (· == 0)).length ≤ 32 ∧ natOfBytes (r.dropWhile (· == 0)) < groupOrder
    · rw [ite_eq_left left, ite_eq_left right, ite_eq_left ⟨left, right⟩]
    · rw [ite_eq_left left, ite_eq_right right, ite_eq_right fun h => right h.2]
  · rw [ite_eq_right left, ite_eq_right (fun h => left h.1 :
      ¬((_ ∧ _) ∧ (r.dropWhile (· == 0)).length ≤ 32 ∧ _))]

end BtcLean.Impl.ISA.RV64.CoreSpend
