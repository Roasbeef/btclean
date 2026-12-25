import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreLinked
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.EvalStrictDecision
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The strict DER test at any address on RV64

  IsValidSignatureEncoding reads the header, both lengths and the first two
  bytes of both integers.

  Checked claims:
  * The function returns one exactly if the encoding is strict.
  * It writes only to its own frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add Counts.same Counts.distance
  StackReads.foreign)
open X86.Eval.Strict (octet small integers contents encoding)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {u : State}
  {sp cell back guard ptr : Word} {sig : List UInt8} {a b : Nat}

/-- The linked address of IsValidSignatureEncoding. -/
abbrev strictDer : Word := coreRV64IsValidSignatureEncodingBase

/-- Every byte of the signature can be read. -/
def SigBytes (p : Permissions) (m : Memory) (ptr : Word) (sig : List UInt8) : Prop :=
  ∀ i < sig.length, DataAccess p.readable (ptr + word i) 1 ∧
    readLE m (ptr + word i) 1 = word (octet sig i)

/-- A range that holds the signature gives every byte. -/
theorem sigBytes (read : Span p.readable ptr sig.length)
    (data : ShaReply.argument m ptr (word sig.length) = sig) : SigBytes p m ptr sig := by
  refine fun i lt => ⟨⟨Nat.mod_one _, read.field i 1 (by omega)⟩, ?_⟩
  rw [Btcd.RiscV.readByte, slice_byte data lt]
  apply BitVec.eq_of_toNat_eq
  simp [word, octet, List.getD, lt]

/-- The outer header fits. -/
private theorem derOuter (linked : Linked p m) (data : SigBytes p m ptr sig)
    (base : r 10 = ptr) (len : r 11 = word sig.length)
    (short : sig.length < 2 ^ 31) :
    CheckedArrives p ⟨strictDer + 20, r, m⟩ (fun t =>
      (∀ j ∈ 2 :: 14 :: saved, t.regs j = r j) ∧ t.mem = m ∧ t.regs 10 = 0 ∧
      if (9 ≤ sig.length ∧ sig.length ≤ 73) ∧ (octet sig 0 = 48 ∧ octet sig 1 = sig.length - 3) ∧
        5 + octet sig 3 < sig.length ∧
        octet sig 3 + octet sig (5 + octet sig 3) + 7 = sig.length
      then t.pc = strictDer + 118 ∧ t.regs 15 = ptr ∧ t.regs 28 = word (octet sig 3) ∧
        t.regs 12 = word (octet sig 3) ∧ t.regs 16 = word (octet sig (5 + octet sig 3)) ∧
        t.regs 6 = word (octet sig 3 + 7)
      else t.pc = strictDer + 48) := by
  have ex := (linked .strictDer).2
  replace linked := (linked .strictDer).1
  simp only [Code.base, Code.image] at linked ex
  have fit : decide (64 < (word sig.length + 18446744073709551607#64).toNat) =
      !decide (9 ≤ sig.length ∧ sig.length ≤ 73) := by
    rw [← decide_not, decide_eq_decide, BitVec.toNat_add, Counts.value (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have x0 := small sig 0
  have x1 := small sig 1
  have x3 := small sig 3
  by_cases one : 9 ≤ sig.length ∧ sig.length ≤ 73
  case neg =>
    rw [decide_eq_false one] at fit
    rv_steps 1 linked ex linked [base, len, fit]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_right fun h => one h.1]⟩
  rw [decide_eq_true one] at fit
  obtain ⟨a0, b0⟩ := data 0 (by omega)
  rw [word, BitVec.add_zero] at a0 b0
  obtain ⟨a1, b1⟩ : _ ∧ readLE m (ptr + 1#64) 1 = _ := data 1 (by omega)
  obtain ⟨a3, b3⟩ : _ ∧ readLE m (ptr + 3#64) 1 = _ := data 3 (by omega)
  have tag : (word (octet sig 0) == 48#64) = decide (octet sig 0 = 48) :=
    Counts.same (k := 48) (by omega) (by decide)
  by_cases two : octet sig 0 = 48
  case neg =>
    rw [decide_eq_false two] at tag
    rv_steps 2 linked ex linked [base, len, fit, b0, tag]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_right fun h => two h.2.1.1]⟩
  rw [decide_eq_true two] at tag
  have less : word sig.length + 18446744073709551613#64 = word (sig.length - 3) := by
    conv_lhs => rw [show sig.length = sig.length - 3 + 3 by omega]
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have total : (word (octet sig 1) != word (sig.length - 3)) =
      !decide (octet sig 1 = sig.length - 3) := by
    rw [bne, Counts.same (by omega) (by omega)]
  by_cases three : octet sig 1 = sig.length - 3
  case neg =>
    rw [decide_eq_false three] at total
    rv_steps 3 linked ex linked [base, len, fit, b0, tag, b1, less, total]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_right fun h => three h.2.1.2]⟩
  rw [decide_eq_true three] at total
  have five : ((word (octet sig 3) + 5#64).truncate 32).signExtend 64 =
      word (octet sig 3 + 5) := by
    rw [show (5#64 : Word) = word 5 from rfl, Counts.add, Counts.signed (by omega)]
  have five2 := shifts (n := octet sig 3 + 5) (by omega)
  have size := Counts.value (n := sig.length) (by omega)
  have size5 := Counts.value (n := octet sig 3 + 5) (by omega)
  by_cases four : 5 + octet sig 3 < sig.length
  case neg =>
    have out : sig.length ≤ octet sig 3 + 5 := by omega
    rv_steps 4 linked ex linked [base, len, fit, b0, tag, b1, less, total, b3, five, five2, size,
      size5, out]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_right fun h => four h.2.2.1]⟩
  have out : ¬ sig.length ≤ octet sig 3 + 5 := by omega
  obtain ⟨a5, b5⟩ := data _ four
  have place : word (octet sig 3 + 5) + ptr = ptr + word (5 + octet sig 3) := by
    rw [BitVec.add_comm, Nat.add_comm]
  have y := small sig (5 + octet sig 3)
  generalize octet sig (5 + octet sig 3) = b at *
  have seven : ((word (octet sig 3) + 7#64).truncate 32).signExtend 64 =
      word (octet sig 3 + 7) := by
    rw [show (7#64 : Word) = word 7 from rfl, Counts.add, Counts.signed (by omega)]
  have whole : ((word b + word (octet sig 3 + 7)).truncate 32).signExtend 64 =
      word (b + (octet sig 3 + 7)) := by
    rw [Counts.add, Counts.signed (by omega)]
  have whole2 := shifts (n := b + (octet sig 3 + 7)) (by omega)
  have sum : (word sig.length != word (b + (octet sig 3 + 7))) =
      !decide (sig.length = b + (octet sig 3 + 7)) := by
    rw [bne, Counts.same (by omega) (by omega)]
  by_cases five_ : sig.length = b + (octet sig 3 + 7)
  case neg =>
    rw [decide_eq_false five_] at sum
    rv_steps 5 linked ex linked [base, len, fit, b0, tag, b1, less, total, b3, five, five2, size,
      size5, out, place, b5, seven, whole, whole2, sum]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_right fun h => five_ (by omega)]⟩
  rw [decide_eq_true five_] at sum
  rv_steps 5 linked ex linked [base, len, fit, b0, tag, b1, less, total, b3, five, five2, size,
    size5, out, place, b5, seven, whole, whole2, sum]
  exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
    rw [ite_eq_left ⟨one, ⟨two, three⟩, four, by omega⟩]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Two shifts sign-extend a byte. It is negative from 128 on. -/
private theorem negative {n : Nat} (byte : n < 256) :
    decide (((((((word n).truncate 32 <<< 24).signExtend 64).truncate 32).sshiftRight 24).signExtend
      64).toInt < (0#64).toInt) = !decide (n < 128) := by
  have all : ∀ j : Fin 256, decide ((((((((word j.val).truncate 32 <<< 24).signExtend 64).truncate
      32).sshiftRight 24).signExtend 64).toInt < (0#64).toInt)) = !decide (j.val < 128) := by
    decide +kernel
  exact all ⟨n, byte⟩

/-- A signed byte load gives a negative number from 128 on. -/
private theorem signedByte {a : Word} {n : Nat} (byte : n < 256) (seen : readLE m a 1 = word n) :
    decide ((0#64).toInt ≤ ((m a).signExtend 64).toInt) = decide (n < 128) := by
  rw [Btcd.RiscV.readByte] at seen
  have eq : m a = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat seen
    rw [Counts.value (by omega), BitVec.toNat_setWidth_of_le (by decide)] at this
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt byte]
  rw [eq]
  have all : ∀ j : Fin 256, decide ((0#64).toInt ≤ ((BitVec.ofNat 8 j.val).signExtend 64).toInt) =
      decide (j.val < 128) := by
    decide +kernel
  exact all ⟨n, byte⟩

/-- The highest bit of a byte. -/
private theorem highBit {n : Nat} (byte : n < 256) :
    word n >>> 7 = if n < 128 then 0 else 1 := by
  have all : ∀ j : Fin 256, word j.val >>> 7 = if j.val < 128 then 0 else 1 := by
    decide +kernel
  exact all ⟨n, byte⟩

/-- The first integer has the right tag, a sign bit of zero and no padding. -/
private theorem derFirst (linked : Linked p m) (data : SigBytes p m ptr sig)
    (long : 9 ≤ sig.length) (byte : a < 256) (base : r 15 = ptr) (len : r 28 = word a) :
    CheckedArrives p ⟨strictDer + 118, r, m⟩ (fun t =>
      (∀ j ∈ 2 :: 14 :: 15 :: 12 :: 16 :: 6 :: 10 :: saved, t.regs j = r j) ∧ t.mem = m ∧
      if (octet sig 2 = 2 ∧ a ≠ 0) ∧ octet sig 4 < 128 ∧
        ¬(a > 1 ∧ octet sig 4 = 0 ∧ octet sig 5 < 128)
      then t.pc = strictDer + 164 else t.pc = strictDer + 48) := by
  have ex := (linked .strictDer).2
  replace linked := (linked .strictDer).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨a2, b2⟩ : _ ∧ readLE m (ptr + 2#64) 1 = _ := data 2 (by omega)
  obtain ⟨a4, b4⟩ : _ ∧ readLE m (ptr + 4#64) 1 = _ := data 4 (by omega)
  obtain ⟨a5, b5⟩ : _ ∧ readLE m (ptr + 5#64) 1 = _ := data 5 (by omega)
  have x2 := small sig 2
  have x4 := small sig 4
  have x5 := small sig 5
  have tag : (word (octet sig 2) != 2#64) = !decide (octet sig 2 = 2) := by
    rw [bne, show (2#64 : Word) = word 2 from rfl, Counts.same (by omega) (by decide)]
  have pos : (word a == 0#64) = decide (a = 0) :=
    Counts.same (k := 0) (by omega) (by decide)
  by_cases one : octet sig 2 = 2
  case neg =>
    rw [decide_eq_false one] at tag
    rv_steps 1 linked ex linked [base, len, b2, tag]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, by rw [ite_eq_right fun h => one h.1.1]⟩
  rw [decide_eq_true one] at tag
  by_cases two : a = 0
  case pos =>
    rw [decide_eq_true two] at pos
    rv_steps 2 linked ex linked [base, len, b2, tag, pos]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, by rw [ite_eq_right fun h => h.1.2 two]⟩
  rw [decide_eq_false two] at pos
  have sign := negative x4
  by_cases three : octet sig 4 < 128
  case neg =>
    rw [decide_eq_false three] at sign
    rv_steps 3 linked ex linked [base, len, b2, tag, pos, b4, sign]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, by rw [ite_eq_right fun h => three h.2.1]⟩
  rw [decide_eq_true three] at sign
  have single : (word a == 1#64) = decide (a = 1) :=
    Counts.same (k := 1) (by omega) (by decide)
  by_cases four : a = 1
  case pos =>
    rw [decide_eq_true four] at single
    rv_steps 4 linked ex linked [base, len, b2, tag, pos, b4, sign, single]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, by
      rw [ite_eq_left ⟨⟨one, two⟩, three, fun h => by omega⟩]⟩
  rw [decide_eq_false four] at single
  have none : (word (octet sig 4) != 0#64) = !decide (octet sig 4 = 0) := by
    rw [bne, show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
  by_cases five : octet sig 4 = 0
  case neg =>
    rw [decide_eq_false five] at none
    rv_steps 5 linked ex linked [base, len, b2, tag, pos, b4, sign, single, none]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, by
      rw [ite_eq_left ⟨⟨one, two⟩, three, fun h => five h.2.1⟩]⟩
  rw [decide_eq_true five] at none
  have next := signedByte x5 b5
  by_cases six : octet sig 5 < 128
  · rw [decide_eq_true six] at next
    rv_steps 6 linked ex linked [base, len, b2, tag, pos, b4, sign, single, none, next]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, by
      rw [ite_eq_right fun h => h.2.2 ⟨by omega, five, six⟩]⟩
  · rw [decide_eq_false six] at next
    rv_steps 6 linked ex linked [base, len, b2, tag, pos, b4, sign, single, none, next]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, by
      rw [ite_eq_left ⟨⟨one, two⟩, three, fun h => six h.2.2⟩]⟩

/-- The second integer has the right tag, a sign bit of zero and no padding. -/
private theorem derSecond (linked : Linked p m) (data : SigBytes p m ptr sig)
    (whole : a + b + 7 = sig.length) (byte : a < 256) (byte2 : b < 256) (base : r 15 = ptr)
    (len : r 12 = word a) (len2 : r 16 = word b) (next : r 6 = word (a + 7)) :
    CheckedArrives p ⟨strictDer + 164, r, m⟩ (fun t =>
      (∀ j ∈ 2 :: 14 :: saved, t.regs j = r j) ∧ t.mem = m ∧ t.pc = strictDer + 48 ∧
      t.regs 10 = if (octet sig (a + 4) = 2 ∧ b ≠ 0) ∧ octet sig (a + 6) < 128 ∧
        ¬(b > 1 ∧ octet sig (a + 6) = 0 ∧ octet sig (a + 7) < 128) then 1 else 0) := by
  have ex := (linked .strictDer).2
  replace linked := (linked .strictDer).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨a4, b4⟩ := data (a + 4) (by omega)
  have x4 := small sig (a + 4)
  have four : ((word a + 4#64).truncate 32).signExtend 64 = word (a + 4) := by
    rw [show (4#64 : Word) = word 4 from rfl, Counts.add, Counts.signed (by omega)]
  have four2 := shifts (n := a + 4) (by omega)
  have six : ((word a + 6#64).truncate 32).signExtend 64 = word (a + 6) := by
    rw [show (6#64 : Word) = word 6 from rfl, Counts.add, Counts.signed (by omega)]
  have six2 := shifts (n := a + 6) (by omega)
  have seven2 := shifts (n := a + 7) (by omega)
  have tag : (word (octet sig (a + 4)) != 2#64) = !decide (octet sig (a + 4) = 2) := by
    rw [bne, show (2#64 : Word) = word 2 from rfl, Counts.same (by omega) (by decide)]
  have pos : (word b == 0#64) = decide (b = 0) :=
    Counts.same (k := 0) (by omega) (by decide)
  have single : (word b == 1#64) = decide (b = 1) :=
    Counts.same (k := 1) (by omega) (by decide)
  have flip (n : Nat) : word n + ptr = ptr + word n := BitVec.add_comm _ _
  by_cases one : octet sig (a + 4) = 2
  case neg =>
    rw [decide_eq_false one] at tag
    rv_steps 1 linked ex linked [base, len, len2, four, four2, flip, b4, tag]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_right fun h => one h.1.1]; rfl⟩
  rw [decide_eq_true one] at tag
  by_cases two : b = 0
  case pos =>
    rw [decide_eq_true two] at pos
    rv_steps 2 linked ex linked [base, len, len2, four, four2, flip, b4, tag, pos]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_right fun h => h.1.2 two]; rfl⟩
  rw [decide_eq_false two] at pos
  obtain ⟨a6, b6⟩ := data (a + 6) (by omega)
  have x6 := small sig (a + 6)
  have sign := negative x6
  by_cases three : octet sig (a + 6) < 128
  case neg =>
    rw [decide_eq_false three] at sign
    rv_steps 3 linked ex linked [base, len, len2, four, four2, flip, b4, tag, pos, six, six2, b6,
      sign]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_right fun h => three h.2.1]; rfl⟩
  rw [decide_eq_true three] at sign
  by_cases four_ : b = 1
  case pos =>
    rw [decide_eq_true four_] at single
    rv_steps 4 linked ex linked [base, len, len2, four, four2, flip, b4, tag, pos, six, six2, b6,
      sign, single]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_left ⟨⟨one, two⟩, three, fun h => by omega⟩]; rfl⟩
  rw [decide_eq_false four_] at single
  have none : (word (octet sig (a + 6)) != 0#64) = !decide (octet sig (a + 6) = 0) := by
    rw [bne, show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
  by_cases five : octet sig (a + 6) = 0
  case neg =>
    rw [decide_eq_false five] at none
    rv_steps 5 linked ex linked [base, len, len2, four, four2, flip, b4, tag, pos, six, six2, b6,
      sign, single, none]
    exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, by
      rw [ite_eq_left ⟨⟨one, two⟩, three, fun h => five h.2.1⟩]; rfl⟩
  rw [decide_eq_true five] at none
  obtain ⟨a7, b7⟩ := data (a + 7) (by omega)
  have x7 := small sig (a + 7)
  rv_steps 6 linked ex linked [base, len, len2, four, four2, flip, b4, tag, pos, six, six2, b6,
    sign, single, none, next, seven2, b7] 48
  refine ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, (highBit x7).trans ?_⟩
  by_cases six : octet sig (a + 7) < 128
  · rw [ite_eq_left six, ite_eq_right fun h => h.2.2 ⟨by omega, five, six⟩]; rfl
  · rw [ite_eq_right six, ite_eq_left ⟨⟨one, two⟩, three, fun h => six h.2.2⟩]; rfl

/-- The body from the size test to the guard test. -/
private theorem derBody (linked : Linked p m) (data : SigBytes p m ptr sig)
    (base : r 10 = ptr) (len : r 11 = word sig.length) (short : sig.length < 2 ^ 31) :
    CheckedArrives p ⟨strictDer + 20, r, m⟩ (fun t =>
      (∀ j ∈ 2 :: 14 :: saved, t.regs j = r j) ∧ t.mem = m ∧ t.pc = strictDer + 48 ∧
      t.regs 10 = if Der.isValidSignatureEncoding sig then 1 else 0) := by
  have rule : Der.isValidSignatureEncoding sig = true ↔ (9 ≤ sig.length ∧ sig.length ≤ 73) ∧
      (octet sig 0 = 48 ∧ octet sig 1 = sig.length - 3) ∧ (5 + octet sig 3 < sig.length ∧
        octet sig 3 + octet sig (5 + octet sig 3) + 7 = sig.length) ∧
      (octet sig 2 = 2 ∧ octet sig 3 ≠ 0) ∧ (octet sig 4 < 128 ∧
        ¬(octet sig 3 > 1 ∧ octet sig 4 = 0 ∧ octet sig 5 < 128)) ∧
      (octet sig (octet sig 3 + 4) = 2 ∧ octet sig (5 + octet sig 3) ≠ 0) ∧
      octet sig (octet sig 3 + 6) < 128 ∧ ¬(octet sig (5 + octet sig 3) > 1 ∧
        octet sig (octet sig 3 + 6) = 0 ∧ octet sig (octet sig 3 + 7) < 128) := by
    rw [encoding]
    simp only [contents, integers, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨t, path, kept, mem, zero, rest⟩ := derOuter linked data base len short
  split at rest
  case isFalse bad =>
    exact ⟨t, path, kept, mem, rest, by
      rw [zero, ite_eq_right fun h => bad ⟨(rule.mp h).1, (rule.mp h).2.1, (rule.mp h).2.2.1⟩]⟩
  case isTrue ok =>
  obtain ⟨pc, r1, m1⟩ := t
  dsimp only at *
  obtain ⟨pc1, base1, len1, len2, len3, next⟩ := rest
  subst pc1 mem
  obtain ⟨t2, path2, kept2, mem2, rest2⟩ := derFirst linked data ok.1.1 (small sig 3) base1 len1
  have down : ∀ j ∈ 2 :: 14 :: saved, t2.regs j = r j := fun j mem =>
    (kept2 j (by simp only [List.mem_cons] at mem ⊢; tauto)).trans (kept j mem)
  split at rest2
  case isFalse bad =>
    exact ⟨t2, path.trans path2, down, mem2, rest2, by
      rw [kept2 10 (by simp), zero, ite_eq_right fun h =>
        bad ⟨(rule.mp h).2.2.2.1, (rule.mp h).2.2.2.2.1⟩]⟩
  case isTrue ok2 =>
  have r15 := (kept2 15 (by simp)).trans base1
  have r12 := (kept2 12 (by simp)).trans len2
  have r16 := (kept2 16 (by simp)).trans len3
  have r6 := (kept2 6 (by simp)).trans next
  obtain ⟨pc, r2, m2⟩ := t2
  dsimp only at *
  subst rest2 mem2
  obtain ⟨t3, path3, kept3, mem3, pc3, bit⟩ := derSecond linked data ok.2.2.2 (small sig 3)
    (small _ _) r15 r12 r16 r6
  refine ⟨t3, (path.trans path2).trans path3, fun j mem => (kept3 j mem).trans (down j mem),
    mem3, pc3, bit.trans ?_⟩
  refine if_congr ?_ rfl rfl
  rw [rule]
  exact ⟨fun h => ⟨ok.1, ok.2.1, ok.2.2, ok2.1, ok2.2, h.1, h.2⟩, fun h =>
    ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- The table entry of the stack guard, relative to the function. -/
private theorem derGuard : coreRV64IsValidSignatureEncodingBase + 7066354#64 = guardSlot := by
  decide

/-- The function decides whether the encoding is strict. -/
theorem strictRule (linked : Linked p u.mem) (room : Room p 64 32 0 sp)
    (call : Calling (sp + 32#64) g m strictDer back u) (even : back.toNat % 2 = 0)
    (seen : GuardSeen p u.mem (sp - BitVec.ofNat 64 64) 96 cell guard)
    (one : u.regs 10 = ptr) (two : u.regs 11 = ptr + word sig.length)
    (short : sig.length < 2 ^ 31) (data : SigBytes p u.mem ptr sig)
    (apart : DisjointRead (sp - BitVec.ofNat 64 64) 96 ptr sig.length) :
    ∃ v, CheckedTrace p u v ∧ CallSite (sp + 32#64) g back v ∧
      Changes (spots sp [(8, 8), (24, 8)]) u.mem v.mem ∧
      v.regs 10 = if Der.isValidSignatureEncoding sig then 1 else 0 := by
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  have ex := (linked .strictDer).2
  have code := (linked .strictDer).1
  simp only [Code.base, Code.image] at code ex
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  have head : CheckedArrives p ⟨strictDer + 0, r, m0⟩ (fun t => t.pc = strictDer + 20 ∧
      t.regs 2 = sp ∧ t.regs 14 = cell ∧ t.regs 10 = ptr ∧ t.regs 11 = word sig.length ∧
      (∀ j ∈ saved, t.regs j = g j) ∧ Changes (spots sp [(8, 8), (24, 8)]) m0 t.mem ∧
      Slots t.mem sp [(8, guard), (24, back)]) := by
    rv_steps 2 code ex room [top, derGuard, one, two, link, seen.slot, seen.value,
      StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, Counts.distance] 20
    refine ⟨_, .refl, rfl, rfl, rfl, one, rfl, ?_, ?_, ?_⟩
    · simp [saved, put_apply, kept]
    · rv_spots
    · simp only [Slots, List.forall_mem_cons]
      refine ⟨?_, ?_, by simp⟩ <;> rv_norm [link]
  obtain ⟨t, path, pc1, top1, r14, r10, r11, kept1, keep, slots⟩ := head
  have linked1 := linked.trace path
  have clear : Clear (spots sp [(8, 8), (24, 8)]) ptr sig.length :=
    StackBlock.Away.clear (z := (18446744073709551552#64, 96)) (by
      rwa [StackBlock.Away, show sp + 18446744073709551552#64 = sp - BitVec.ofNat 64 64 by
        rw [BitVec.sub_eq_add_neg]; rfl]) (by decide)
  have data1 : SigBytes p t.mem ptr sig := fun i lt => ⟨(data i lt).1, by
    rw [keep.read (clear.field i 1 (by omega)), (data i lt).2]⟩
  have seen1 := seen
  obtain ⟨pc, r1, m1⟩ := t
  dsimp only at *
  subst pc1
  obtain ⟨t2, path2, kept2, mem2, pc2, bit⟩ := derBody linked1 data1 r10 r11 short
  have linked2 := linked1.trace path2
  have top2 := (kept2 2 (by simp)).trans top1
  have r14 := (kept2 14 (by simp)).trans r14
  have kept3 : ∀ j ∈ saved, t2.regs j = g j := fun j mem =>
    (kept2 j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))).trans (kept1 j mem)
  obtain ⟨pc, r2, m2⟩ := t2
  dsimp only at *
  subst pc2 mem2
  have code := (linked2 .strictDer).1
  simp only [Code.base, Code.image] at code
  simp only [Slots, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at slots
  obtain ⟨g0, gb, -⟩ := slots
  have value : readLE m2 cell 8 = guard := by
    refine (keep.read ?_).trans seen.value
    exact StackBlock.Away.clear (z := (18446744073709551552#64, 96)) (by
      rw [StackBlock.Away, show sp + 18446744073709551552#64 = sp - BitVec.ofNat 64 64 by
        rw [BitVec.sub_eq_add_neg]; rfl]
      exact seen.gap) (by decide)
  have tail : CheckedArrives p ⟨strictDer + 48, r2, m2⟩ (fun v => v.pc = back ∧
      v.regs 2 = sp + 32#64 ∧ (∀ j ∈ saved, v.regs j = r2 j) ∧ v.regs 10 = r2 10 ∧
      v.mem = m2) := by
    rv_steps 2 code ex room [top2, r14, g0, value, gb]
    exact ⟨_, .refl, even_link even, rfl, by simp [saved, put_apply], rfl, rfl⟩
  obtain ⟨v, path3, pc3, top3, kept4, bit2, mem3⟩ := tail
  exact ⟨v, (path.trans path2).trans path3, ⟨pc3, top3, fun j mem =>
    (kept4 j mem).trans (kept3 j mem)⟩, mem3 ▸ keep, bit2.trans bit⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
