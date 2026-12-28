import BtcLean.Impl.ISA.Secp.Parse
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The bytes of a signature object

  A signature object of libsecp256k1 has the two scalars, each with 32 bytes, least significant
  byte first.

  Checked claims:
  * The four words at a place have the value of the 32 bytes there.
  * The 64 bytes of `secpSig r s` are exactly the objects whose words have the values `r` and `s`.
  * `natOfBytes_argument`: the big-endian value of 32 bytes is `bigEndian` of their four words.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic (number number_lt number_split readLE_toNat)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Tape (limbs)
open BtcLean.Secp256k1 (natOfBytes natOfBytes_append_singleton)

variable {m : Memory} {p : Word} {a b n : Nat}

/-- The 64 bytes of a signature object. -/
def secpSig (a b : Nat) : Vector UInt8 64 :=
  Vector.ofFn fun i =>
    if i.val < 32 then UInt8.ofNat (a / 256 ^ i.val) else UInt8.ofNat (b / 256 ^ (i.val - 32))

/-- Bytes with the digits of a number have its value. -/
theorem number_digits (digit : ∀ i < n, (m (p + BitVec.ofNat 64 i)).toNat = a / 256 ^ i % 256) :
    number m p n = a % 256 ^ n := by
  induction n with
  | zero => rw [number, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [number, ih fun i lt => digit i (by omega), digit n (by omega), Nat.mod_pow_succ,
      Nat.mul_comm]

/-- Bytes with the value of a number have its digits. -/
theorem digits_number (value : number m p n = a) {i : Nat} (lt : i < n) :
    (m (p + BitVec.ofNat 64 i)).toNat = a / 256 ^ i % 256 := by
  have split := number_split m p i (n - i)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt lt), value] at split
  obtain ⟨k, size⟩ : ∃ k, n - i = 1 + k := ⟨n - i - 1, by omega⟩
  rw [size, number_split m _ 1 k] at split
  have one : number m (p + BitVec.ofNat 64 i) 1 = (m (p + BitVec.ofNat 64 i)).toNat := by
    rw [number, number, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
    exact congrArg (fun x => (m x).toNat) (BitVec.add_zero _)
  rw [split, one, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (number_lt m p i), Nat.zero_add, Nat.pow_one, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (m (p + BitVec.ofNat 64 i)).isLt]

/-- The four words at an address. -/
def quad (m : Memory) (p : Word) : List Word :=
  [readLE m p 8, readLE m (p + 8) 8, readLE m (p + 16) 8, readLE m (p + 24) 8]

/-- Four words have the value of their 32 bytes. -/
theorem limbs_quad (m : Memory) (p : Word) : limbs 64 (quad m p) = number m p 32 := by
  have part (q : Word) : (readLE m q 8).toNat = number m q 8 := readLE_toNat m q (by omega)
  have at_ (i j : Nat) : p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i + j) :=
    by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by rfl, number_split, number_split, number_split]
  simp only [at_]
  simp only [quad, limbs, part]
  change _ = number m p 8 + 256 ^ 8 * (number m (p + 8) 8 +
    256 ^ 8 * (number m (p + 16) 8 + 256 ^ 8 * number m (p + 24) 8))
  omega

/-- The bytes of a signature object. -/
private theorem argument_sig (m : Memory) (p : Word) (a b : Nat) :
    ShaReply.argument m p 64 = (secpSig a b).toList ↔
      (∀ i < 32, (m (p + BitVec.ofNat 64 i)).toNat = a / 256 ^ i % 256) ∧
      ∀ i < 32, (m (p + 32 + BitVec.ofNat 64 i)).toNat = b / 256 ^ i % 256 := by
  have shift (i : Nat) : p + 32 + BitVec.ofNat 64 i = p + word (32 + i) := by
    rw [BitVec.add_assoc]
    change p + (32#64 + BitVec.ofNat 64 i) = p + BitVec.ofNat 64 (32 + i)
    rw [BitVec.ofNat_add]
  have size : (ShaReply.argument m p 64).length = 64 := by
    unfold ShaReply.argument
    rw [List.length_ofFn]
    rfl
  have length : (secpSig a b).toList.length = 64 := by simp
  have byte (i : Nat) (lt : i < 64) :
      (ShaReply.argument m p 64)[i]'(by omega) = UInt8.ofBitVec (m (p + word i)) := by
    unfold ShaReply.argument
    rw [List.getElem_ofFn]
  have sig (i : Nat) (lt : i < 64) : (secpSig a b).toList[i]'(by omega) =
      if i < 32 then UInt8.ofNat (a / 256 ^ i) else UInt8.ofNat (b / 256 ^ (i - 32)) := by
    simp [secpSig]
  have same (x : BitVec 8) (y : Nat) : UInt8.ofBitVec x = UInt8.ofNat y ↔ x.toNat = y % 256 := by
    rw [← UInt8.toNat_inj, UInt8.toNat_ofNat']
    rfl
  constructor
  · intro h
    have get (i : Nat) (lt : i < 64) : UInt8.ofBitVec (m (p + word i)) =
        if i < 32 then UInt8.ofNat (a / 256 ^ i) else UInt8.ofNat (b / 256 ^ (i - 32)) := by
      rw [← byte i lt, ← sig i lt]
      exact List.getElem_of_eq h _
    refine ⟨fun i lt => (same _ _).mp ?_, fun i lt => (same _ _).mp ?_⟩
    · rw [show BitVec.ofNat 64 i = word i from rfl, get i (by omega), ite_eq_left lt]
    · rw [shift, get (32 + i) (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · rintro ⟨first, second⟩
    refine List.ext_getElem (by omega) fun i small _ => ?_
    have lt : i < 64 := by omega
    rw [byte i lt, sig i lt]
    split
    · exact (same _ _).mpr (first i ‹_›)
    · have := second (i - 32) (by omega)
      rw [shift, show 32 + (i - 32) = i by omega] at this
      exact (same _ _).mpr this

/-- The bytes of `secpSig a b` are the objects with the values `a` and `b`. -/
theorem argument_secpSig (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    ShaReply.argument m p 64 = (secpSig a b).toList ↔
      limbs 64 (quad m p) = a ∧ limbs 64 (quad m (p + 32)) = b := by
  have size : (256 : Nat) ^ 32 = 2 ^ 256 := by norm_num
  rw [argument_sig, limbs_quad, limbs_quad]
  constructor
  · rintro ⟨first, second⟩
    rw [number_digits first, number_digits second, size, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb]
    exact ⟨rfl, rfl⟩
  · rintro ⟨first, second⟩
    exact ⟨fun _ lt => digits_number first lt, fun _ lt => digits_number second lt⟩

/-- A read of 64 bytes is two reads of 32 bytes. -/
theorem argument_halves (m : Memory) (p : Word) :
    ShaReply.argument m p 64 = ShaReply.argument m p 32 ++ ShaReply.argument m (p + 32) 32 := by
  have shift (i : Nat) : p + 32 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (32 + i) := by
    rw [BitVec.add_assoc]
    change p + (32#64 + BitVec.ofNat 64 i) = _
    rw [BitVec.ofNat_add]
  change List.ofFn (fun i : Fin (32 + 32) => UInt8.ofBitVec (m (p + BitVec.ofNat 64 i.val))) = _
  rw [List.ofFn_add]
  refine congrArg _ (List.ofFn_inj.mpr (funext fun i => ?_))
  change _ = UInt8.ofBitVec (m (p + 32 + BitVec.ofNat 64 i.val))
  rw [shift]
  rfl

private theorem natOfBytes_append (a b : List UInt8) :
    natOfBytes (a ++ b) = natOfBytes a * 256 ^ b.length + natOfBytes b := by
  induction b using List.reverseRecOn with
  | nil => simp [natOfBytes]
  | append_singleton b x ih =>
    rw [← List.append_assoc, natOfBytes_append_singleton, natOfBytes_append_singleton, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

private theorem append_byte {n : Nat} (x : BitVec n) (y : BitVec 8) :
    (x ++ y).toNat = x.toNat * 256 + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- The big-endian value of eight bytes is the reversed word. -/
private theorem natOfBytes_word (m : Memory) (p : Word) :
    natOfBytes (ShaReply.argument m p 8) = (swap (readLE m p 8)).toNat := by
  have bytes : ShaReply.argument m p 8 = [m (p + 0), m (p + 1), m (p + 2), m (p + 3),
      m (p + 4), m (p + 5), m (p + 6), m (p + 7)].map UInt8.ofBitVec := rfl
  have word_ : readLE m p 8 = 0#64 ||| ((m (p + 0)).zeroExtend 64 <<< 0) |||
      ((m (p + 1)).zeroExtend 64 <<< 8) ||| ((m (p + 2)).zeroExtend 64 <<< 16) |||
      ((m (p + 3)).zeroExtend 64 <<< 24) ||| ((m (p + 4)).zeroExtend 64 <<< 32) |||
      ((m (p + 5)).zeroExtend 64 <<< 40) ||| ((m (p + 6)).zeroExtend 64 <<< 48) |||
      ((m (p + 7)).zeroExtend 64 <<< 56) := rfl
  rw [bytes, word_]
  generalize m (p + 0) = b0
  generalize m (p + 1) = b1
  generalize m (p + 2) = b2
  generalize m (p + 3) = b3
  generalize m (p + 4) = b4
  generalize m (p + 5) = b5
  generalize m (p + 6) = b6
  generalize m (p + 7) = b7
  have reversed : swap (0#64 ||| (b0.zeroExtend 64 <<< 0) ||| (b1.zeroExtend 64 <<< 8) |||
      (b2.zeroExtend 64 <<< 16) ||| (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) |||
      (b5.zeroExtend 64 <<< 40) ||| (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 := by
    unfold swap
    bv_decide
  rw [reversed]
  simp only [append_byte, natOfBytes, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, UInt8.toNat_ofBitVec, Nat.zero_mul, Nat.zero_add]

/-- The big-endian value of 32 bytes is the value of their four words. -/
theorem natOfBytes_argument (m : Memory) (p : Word) :
    natOfBytes (ShaReply.argument m p 32) = bigEndian (quad m p) := by
  have split : ShaReply.argument m p 32 = ShaReply.argument m p 8 ++
      (ShaReply.argument m (p + 8) 8 ++ (ShaReply.argument m (p + 16) 8 ++
        ShaReply.argument m (p + 24) 8)) := by
    have at_ (i j : Nat) : p + BitVec.ofNat 64 i + BitVec.ofNat 64 j =
        p + BitVec.ofNat 64 (i + j) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have shifted (i : Nat) : ShaReply.argument m (p + BitVec.ofNat 64 i) 8 =
        List.ofFn fun j : Fin 8 => UInt8.ofBitVec (m (p + BitVec.ofNat 64 (i + j.val))) := by
      change List.ofFn (fun j : Fin 8 =>
        UInt8.ofBitVec (m (p + BitVec.ofNat 64 i + BitVec.ofNat 64 j.val))) = _
      simp only [at_]
    have first : ShaReply.argument m p 8 = ShaReply.argument m (p + BitVec.ofNat 64 0) 8 :=
      congrArg (fun q => ShaReply.argument m q 8) (BitVec.add_zero p).symm
    change _ = _ ++ (ShaReply.argument m (p + BitVec.ofNat 64 8) 8 ++
      (ShaReply.argument m (p + BitVec.ofNat 64 16) 8 ++
        ShaReply.argument m (p + BitVec.ofNat 64 24) 8))
    rw [first, shifted, shifted, shifted, shifted]
    rfl
  have size (q : Word) : (ShaReply.argument m q 8).length = 8 := List.length_ofFn ..
  rw [split, natOfBytes_append, natOfBytes_append, natOfBytes_append]
  simp only [List.length_append, size, natOfBytes_word, bigEndian, quad, limbs, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
  omega

end BtcLean.Impl.ISA.Secp
