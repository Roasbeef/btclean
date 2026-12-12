import BtcLean.Impl.ISA.RV64.FinalityDecode

/-!
  # Streaming instruction checks

  Evaluating an array lookup at a large offset repeatedly makes kernel
  checking expensive. A list cursor retains just the unconsumed bytes.
  The next operation uses at most four of them.

  Checked claims:
  * The first two parcels at a cursor decode exactly as in the whole symbol.
  * The streaming count agrees with the original instruction count.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- At most four bytes of the symbol beginning at the specified offset. -/
def window (code : Array (BitVec 8)) (off : Nat) : Array (BitVec 8) :=
  ((code.toList.drop off).take 4).toArray

private theorem mappedWindow {code : Array (BitVec 8)} (fits : code.size ≤ 2 ^ 64) (off : Nat) :
    Text.Mapped (BitVec.ofNat 64 off) (window code off) (Text.text 0 code) := by
  intro i hi
  have bound : off + i < code.size := by
    simp only [window, List.size_toArray, List.length_take, List.length_drop,
      Array.length_toList] at hi
    omega
  have small := Nat.mod_eq_of_lt (lt_of_lt_of_le bound fits)
  have sub (x : Word) : x - 0 = x := BitVec.sub_zero x
  rw [Text.text, ← BitVec.ofNat_add, sub, BitVec.toNat_ofNat, small,
    getElem!_pos (window code off) i hi]
  simp [window, bound]

/-- Decoding this window at zero gives exactly the original instruction
and width or the same failure, including truncated final parcels. -/
theorem decode_window {code : Array (BitVec 8)} (fits : code.size ≤ 2 ^ 64) (off : Nat) :
    decodeAt (window code off) 0 = decodeAt code off := by
  have size : (window code off).size = min 4 (code.size - off) := by simp [window]
  have eq (n : Nat) (h : off + n ≤ code.size) (small : n ≤ 4) :
      imageWord (window code off) 0 n = imageWord code off n := by
    have e := read_image (mappedWindow fits off) (by omega) 0 n (by omega)
    rw [show BitVec.ofNat 64 off + BitVec.ofNat 64 0 = BitVec.ofNat 64 off from
      BitVec.add_zero _] at e
    exact congrArg BitVec.toNat e.symm
  have half : 0 + 2 ≤ (window code off).size ↔ off + 2 ≤ code.size := by omega
  have full : 0 + 4 ≤ (window code off).size ↔ off + 4 ≤ code.size := by omega
  unfold decodeAt
  simp only [half, full]
  split
  · rename_i h
    rw [eq 2 h (by decide)]
    by_cases four : off + 4 ≤ code.size
    · rw [eq 4 four (by decide)]
    · simp only [four, ↓reduceIte]
  · rfl

/-- Scan from the current suffix, reading no more than two instruction parcels. -/
def countSuffix (bs : List (BitVec 8)) : Nat → Option (Nat × Nat)
  | 0 => if bs.isEmpty then some (0, 0) else none
  | k + 1 => do
    if bs.isEmpty then return (0, 0)
    let (_, n) ← decodeAt (bs.take 4).toArray 0
    let (total, short) ← countSuffix (bs.drop n) k
    return (total + 1, short + if n = 2 then 1 else 0)

/-- When the offset lies in the image or at its end, counting the
remaining list gives the same result as walking the original array. -/
theorem countSuffix_eq {code : Array (BitVec 8)} (fits : code.size ≤ 2 ^ 64)
    (off fuel : Nat) (inRange : off ≤ code.size) :
    countSuffix (code.toList.drop off) fuel = decodeCounts code off fuel := by
  have done (p : Nat) (hp : p ≤ code.size) :
      (code.toList.drop p).isEmpty = true ↔ p = code.size := by
    rw [List.isEmpty_iff, List.drop_eq_nil_iff, Array.length_toList]
    omega
  induction fuel generalizing off with
  | zero => simp only [countSuffix, decodeCounts, done off inRange]
  | succ k ih =>
    rw [countSuffix, decodeCounts]
    simp only [done off inRange]
    split
    · rfl
    · rw [show ((code.toList.drop off).take 4).toArray = window code off from rfl,
        decode_window fits]
      cases dec : decodeAt code off with
      | none => rfl
      | some pair =>
        obtain ⟨op, n⟩ := pair
        have size := (decodeAt_bounds dec).2
        simp only [Option.bind_eq_bind, Option.bind_some, List.drop_drop, ih _ size]

end BtcLean.Impl.ISA.RV64
