import BtcLean.Crypto.Secp256k1.Ecdsa
import BtcLean.Crypto.Secp256k1.PubKey
import BtcLean.Impl.ISA.Secp.Lift
import BtcLean.Impl.ISA.Secp.Multiply
import BtcLean.Impl.ISA.Secp.Scalar
import BtcLean.Impl.ISA.Secp.Storage
import Std.Tactic.BVDecide

/-!
  # What the public key parsers compute

  A parsed key is a point in its stored form. The parsers reject a coordinate that is not below
  the field prime, which they test limb by limb.

  Checked claims:
  * The limb test tells whether an element is below the field prime.
  * A point that `liftX` returns has the given coordinate and another one below the prime.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1

/-- The function fills eight words with zero bytes. The first argument word is the byte and the
second one is the number of bytes. -/
def Fills (f : Result) : Prop := ∀ j < 8, f [0, 64] j = 0

/-- The words are the stored form of a point. -/
def IsStorage (ws : List Word) : Point → Prop
  | .affine x y => limbs 64 (ws.take 4) = x ∧ limbs 64 (ws.drop 4) = y
  | .infinity => False

/-- The function parses an x-only public key. The four argument words hold the 32 bytes. The first
eight result words are the stored form of the point and the last one is 1 if there is a point. -/
def ParsesXOnly (f : Result) : Prop :=
  ∀ a : List Word, a.length = 4 →
    match liftX (bigEndian a) with
    | some P => f a 8 = 1 ∧ IsStorage (Secp.row f 8 a) P
    | none => f a 8 = 0 ∧ Secp.row f 8 a = List.replicate 8 0

/-- The words report this key: 1 and the stored form of the point, or 0 and zero bytes. -/
def Reports (flag : Word) (stored : List Word) : Option Point → Prop
  | some P => flag = 1 ∧ IsStorage stored P
  | none => flag = 0 ∧ stored = List.replicate 8 0

/-- The point of an encoded public key with the given tag byte and length. The two lists of words
hold the bytes of the two coordinates. -/
def publicKey (tag len : Word) (x y : List Word) : Option Point :=
  if len = 33 then
    if tag = 2 ∨ tag = 3 then liftXWithParity (bigEndian x) (tag == 3) else none
  else if len = 65 then
    if (tag = 4 ∨ tag = 6 ∨ tag = 7) ∧ (Point.affine (bigEndian x) (bigEndian y)).OnCurve ∧
        (tag = 4 ∨ (bigEndian y % 2 == 1) = (tag == 7)) then
      some (.affine (bigEndian x) (bigEndian y))
    else none
  else none

/-- On bytes, `publicKey` is the SEC1 parser. -/
theorem publicKey_parseSec1 {x y : List Word} {xs ys : List UInt8} (lx : xs.length = 32)
    (ly : ys.length = 32) (vx : natOfBytes xs = bigEndian x) (vy : natOfBytes ys = bigEndian y)
    (tag : UInt8) :
    publicKey (BitVec.ofNat 64 tag.toNat) 33 x y = parseSec1 (tag :: xs) ∧
      publicKey (BitVec.ofNat 64 tag.toNat) 65 x y = parseSec1 (tag :: (xs ++ ys)) := by
  have same (k : UInt8) : BitVec.ofNat 64 tag.toNat = BitVec.ofNat 64 k.toNat ↔ tag = k := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_trans tag.toNat_lt (by decide)), Nat.mod_eq_of_lt
      (Nat.lt_trans k.toNat_lt (by decide))] at this
    exact UInt8.toNat_inj.mp this
  have two : (BitVec.ofNat 64 tag.toNat = 2#64) ↔ tag = 2 := same 2
  have three : (BitVec.ofNat 64 tag.toNat = 3#64) ↔ tag = 3 := same 3
  have four : (BitVec.ofNat 64 tag.toNat = 4#64) ↔ tag = 4 := same 4
  have six : (BitVec.ofNat 64 tag.toNat = 6#64) ↔ tag = 6 := same 6
  have seven : (BitVec.ofNat 64 tag.toNat = 7#64) ↔ tag = 7 := same 7
  have odd : (BitVec.ofNat 64 tag.toNat == 3#64) = (tag == 3) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, three]
  have odd' : (BitVec.ofNat 64 tag.toNat == 7#64) = (tag == 7) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, seven]
  have long : (xs ++ ys).length = 64 := by rw [List.length_append, lx, ly]
  have first : (xs ++ ys).take 32 = xs := List.take_left' lx
  have second : (xs ++ ys).drop 32 = ys := List.drop_left' lx
  have ne : (33 : Word) ≠ 65 := by decide
  constructor
  · simp [publicKey, parseSec1, two, three, odd, lx, vx]
  · simp [publicKey, parseSec1, four, six, seven, odd', long, first, second, vx, vy, ite_and]

/-- The function parses an encoded public key. The argument words are the tag byte, the 64 bytes
after it and the length of the key. -/
def ParsesPublicKey (f : Result) : Prop :=
  ∀ (tag len : Word) (x y : List Word), x.length = 4 → y.length = 4 → tag.toNat < 256 →
    Reports (f (tag :: (x ++ y ++ [len])) 8) (Secp.row f 8 (tag :: (x ++ y ++ [len])))
      (publicKey tag len x y)

/-- The function copies the 32 bytes of four words. The last argument word is the number of
bytes. -/
def Copies32 (f : Result) : Prop := ∀ a : List Word, a.length = 4 → Secp.row f 4 (a ++ [32]) = a

/-- The function parses a signature from two numbers with 32 bytes. The eight argument words hold
the bytes. If both numbers are below the group order, the first eight result words are the two
scalars and the last one is 1. Otherwise all nine are 0. -/
def ParsesCompact (f : Result) : Prop :=
  ∀ a : List Word, a.length = 8 →
    if bigEndian (a.take 4) < groupOrder ∧ bigEndian (a.drop 4) < groupOrder then
      f a 8 = 1 ∧ scalar ((Secp.row f 8 a).take 4) = bigEndian (a.take 4) ∧
        scalar ((Secp.row f 8 a).drop 4) = bigEndian (a.drop 4)
    else f a 8 = 0 ∧ Secp.row f 8 a = List.replicate 8 0

/-- The function normalizes a signature in its place. The eight argument words are the two scalars.
The first eight result words are the normalized pair, and the last one is 1 if the second scalar
was replaced. -/
def NormalizesSignature (f : Result) : Prop :=
  ∀ a : List Word, a.length = 8 → scalar (a.drop 4) < groupOrder →
    f a 8 = (if groupOrder / 2 < scalar (a.drop 4) then 1 else 0) ∧
      (Secp.row f 8 a).take 4 = a.take 4 ∧
      scalar ((Secp.row f 8 a).drop 4) = Ecdsa.normalizeS (scalar (a.drop 4))

/-- The result of a comparison. -/
theorem less_apply (x y : Word) :
    Binary.apply .less x y = if x.toNat < y.toNat then 1 else 0 := by
  change bit (Nat.blt x.toNat y.toNat) = _
  cases h : Nat.blt x.toNat y.toNat
  · rw [ite_eq_right fun lt => by rw [Nat.blt_eq.mpr lt] at h; exact nomatch h]
    rfl
  · rw [ite_eq_left (Nat.blt_eq.mp h)]
    rfl

/-- The result of a test for equality. -/
theorem equal_apply (x y : Word) : Binary.apply .equal x y = if x = y then 1 else 0 := by
  change bit (x == y) = _
  by_cases h : x = y
  · rw [ite_eq_left h, h, beq_self_eq_true]
    rfl
  · rw [ite_eq_right h, beq_false_of_ne h]
    rfl

/-- The upper limb of the field prime, tested by an addition. -/
theorem top_saturated (v : Word) : v + 0xffff000000000001#64 = 0 ↔ v = 0xffffffffffff := by
  bv_decide

/-- An element with tight limbs is not below the field prime exactly if the upper limbs are
saturated and the lowest one is large. -/
theorem element_large {l0 l1 l2 l3 l4 : Word} (tightly : Within [l0, l1, l2, l3, l4] tight) :
    fieldPrime ≤ element [l0, l1, l2, l3, l4] ↔
      l3 &&& l2 &&& l1 = 0xfffffffffffff ∧ l4 = 0xffffffffffff ∧
        0xffffefffffc2e < l0.toNat := by
  simp only [Within, tight, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at tightly
  obtain ⟨h0, h1, h2, h3, h4⟩ := tightly
  have saturated : l3 &&& l2 &&& l1 = 0xfffffffffffff ↔
      l1.toNat = 2 ^ 52 - 1 ∧ l2.toNat = 2 ^ 52 - 1 ∧ l3.toNat = 2 ^ 52 - 1 := by
    have b1 : l1 ≤ 0xfffffffffffff := h1
    have b2 : l2 ≤ 0xfffffffffffff := h2
    have b3 : l3 ≤ 0xfffffffffffff := h3
    have : l3 &&& l2 &&& l1 = 0xfffffffffffff ↔
        l1 = 0xfffffffffffff ∧ l2 = 0xfffffffffffff ∧ l3 = 0xfffffffffffff := by
      clear h0 h1 h2 h3 h4
      bv_decide
    rw [this, ← BitVec.toNat_inj, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
    rfl
  have top : l4 = 0xffffffffffff ↔ l4.toNat = 2 ^ 48 - 1 := by
    rw [← BitVec.toNat_inj]
    rfl
  rw [saturated, top, fieldPrime]
  simp only [element, limbs]
  omega

/-- A point that `liftXWithParity` returns has the given coordinate. -/
theorem liftXWithParity_affine {x : Nat} {odd : Bool} {P : Point}
    (h : liftXWithParity x odd = some P) :
    ∃ y, P = .affine x y ∧ (Point.affine x y).OnCurve := by
  have on := liftXWithParity_onCurve h
  unfold liftXWithParity at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact ⟨_, rfl, on⟩
    · contradiction
  · contradiction

/-- A point that `liftX` returns has the given coordinate. -/
theorem liftX_affine {x : Nat} {P : Point} (h : liftX x = some P) :
    ∃ y, P = .affine x y ∧ (Point.affine x y).OnCurve :=
  liftXWithParity_affine h

/-- The point reader with the parity of an even `y`, as `liftX` takes it. -/
theorem LiftsX.even {f : Result} (lifts : LiftsX f) {x : List Word} (five : x.length = 5)
    (within : Within x (magnitude 1)) :
    match liftX (element x % fieldPrime) with
    | some P => f (x ++ [0]) 11 = 1 ∧ IsGe (Secp.row f 11 (x ++ [0])) P.toMathlib
    | none => f (x ++ [0]) 11 = 0 := by
  have := lifts (x ++ [0]) (Within.append within (.cons (by decide : (0 : Word).toNat ≤ 1) .nil))
  have taken : (x ++ [0]).take 5 = x := List.take_left' five
  have parity : (x ++ [0]).getD 5 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), five]
    rfl
  rw [taken, parity] at this
  exact this

end BtcLean.Impl.ISA.Secp
