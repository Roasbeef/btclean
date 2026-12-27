import BtcLean.Impl.ISA.Secp.Multiply
import BtcLean.Impl.ISA.Secp.Reduce

/-!
  # The stored form of a point

  libsecp256k1 stores a point in 64 bytes: two numbers with four 64-bit words. The public keys
  that the library gives out have this form.

  Checked claims:
  * An equation between bit vectors gives the statement about the function.
-/

namespace BtcLean.Impl.ISA.Secp

set_option exponentiation.threshold 520

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (fieldPrime)

variable {F : Calls} {e : Extract} {last : Nat}

/-- The function reads a point from its stored form. The last word of a point is zero. -/
def ReadsStorage (f : Result) : Prop :=
  ∀ a : List Word, a.length = 8 →
    Within (row f 5 a) tight ∧ element (row f 5 a) = limbs 64 (a.take 4) ∧
      Within ((row f 10 a).drop 5) tight ∧ element ((row f 10 a).drop 5) = limbs 64 (a.drop 4) ∧
      f a 10 = 0

/-- The function copies eight words. The ninth argument word is the number of bytes. -/
def Copies (f : Result) : Prop :=
  ∀ a : List Word, a.length = 8 → row f 8 (a ++ [64]) = a

/-- The function writes the stored form of a point. The first eleven result words are the point,
which does not change, and the next eight words are the stored form. -/
def WritesStorage (f : Result) : Prop :=
  ∀ a : List Word, Within a (magnitude 32 ++ magnitude 32 ++ [2 ^ 64 - 1]) →
    row f 11 a = a ∧
      limbs 64 (((row f 19 a).drop 11).take 4) = element (a.take 5) % fieldPrime ∧
      limbs 64 ((row f 19 a).drop 15) = element ((a.drop 5).take 5) % fieldPrime

private theorem room {xs : List Word} (h : xs.length = 4) : limbs 64 xs < 2 ^ 320 :=
  Nat.lt_trans (scalar_lt h) (by decide)

private theorem tight_lt {xs : List Word} (h : Within xs tight) : limbs 52 xs < 2 ^ 320 :=
  Nat.lt_of_le_of_lt (limbs_le h) (by decide)

/-- A checked function reads a point from its stored form. -/
theorem ReadsStorage.of_check {x y : List Operand} (numbers : e.numbered 8 last = true)
    (outs : e.outs = x ++ y ++ [.const 0]) (five : x.length = 5) (more : y.length = 5)
    (final : ∀ args w, Trace F e last args w →
      (wide 52 (x.map (·.of w)) = wide 64 [w 0, w 1, w 2, w 3] ∧
        Within (x.map (·.of w)) tight) ∧
      (wide 52 (y.map (·.of w)) = wide 64 [w 4, w 5, w 6, w 7] ∧
        Within (y.map (·.of w)) tight)) : ReadsStorage (e.eval F) := by
  intro a ha
  have trace := Extract.trace (F := F) (e := e) (args := a) (last := last) (by rwa [ha])
  generalize wordOf F a e.ops = w at trace
  have eq : a = [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7] := by
    rw [arguments trace, ha]
    rfl
  obtain ⟨⟨first, firstSmall⟩, second, secondSmall⟩ := final a w trace
  have result := trace.result
  rw [Extract.result, outs] at result
  have size : (x ++ y ++ [Operand.const 0]).length = 11 := by simp [five, more]
  rw [size] at result
  have ten : row (e.eval F) 10 a = x.map (·.of w) ++ y.map (·.of w) := by
    have := congrArg (List.take 10) result
    rw [← List.map_take, List.take_range, List.map_append, List.map_append,
      List.take_left' (by simp [five, more])] at this
    exact this
  have low : row (e.eval F) 5 a = x.map (·.of w) := by
    have := congrArg (List.take 5) ten
    rw [List.take_left' (by simp [five])] at this
    rwa [row, ← List.map_take, List.take_range] at this
  have flag : e.eval F a 10 = 0 := by
    have := congrArg (·.getD 10 0) result
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right, five, more, Operand.of]
      using this
  rw [low, ten, List.drop_left' (by simp [five])]
  have split : a.take 4 = [w 0, w 1, w 2, w 3] ∧ a.drop 4 = [w 4, w 5, w 6, w 7] := by
    rw [eq]
    exact ⟨rfl, rfl⟩
  refine ⟨firstSmall, ?_, secondSmall, ?_, flag⟩
  · rw [split.1, element, ← wide_value (tight_lt firstSmall), first, wide_value (room rfl)]
  · rw [split.2, element, ← wide_value (tight_lt secondSmall), second, wide_value (room rfl)]

/-- The number in the stored words is the number in tight limbs. -/
theorem stored_value {x y : List Word} (four : x.length = 4) (small : Within y tight)
    (same : wide 64 x = wide 52 y) : limbs 64 x = element y := by
  rw [element, ← wide_value (room four), same, wide_value (tight_lt small)]

end BtcLean.Impl.ISA.Secp
