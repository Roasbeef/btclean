import BtcLean.Impl.ISA.RV64.CoreSecp.ScalarArithmetic
import BtcLean.Impl.ISA.Secp.Signed

/-!
  # The update of `d` and `e` in the modular inverse of Bitcoin Core

  `secp256k1_modinv64_update_de_62` applies the matrix of 62 divsteps to the numbers `d` and `e`
  modulo the modulus, and divides by `2 ^ 62`.

  Checked claims:
  * `updateDe62_first`, `updateDe62_second`: for each row of the matrix the linked code gives five
    limbs whose value times `2 ^ 62` is the row applied to `d` and `e` plus a multiple of the
    modulus.
  The proofs of the two rows are the same but for the numbers of the words. They were written by a
  script from the equations that `tape_cone` gives.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.Btcd.RiscV (Word)

/-- `secp256k1_modinv64_update_de_62`. The arguments are the limbs of `d` and `e`, the matrix, the
limbs of the modulus and the inverse of the modulus. -/
def updateDe62 : Function where
  entry := 0x6a3f46
  number := 60
  objects := [{ reg := 10, words := 5, read := true, written := true },
    { reg := 11, words := 5, read := true, written := true },
    { reg := 12, words := 4, read := true, written := false },
    { reg := 13, words := 6, read := true, written := false }]
  scalars := []
  sp := 2
  frame := 14
  result := none
  kept := saved
  code := modinv64UpdateDe62Code
  pools := []
  callees := []
  joins := [(0x6a40a0, 0x6a40d2), (0x6a4152, 0x6a4182), (0x6a4208, 0x6a4238)]

read_function updateDe62 4000

/-- The bounds of the arguments of the update. -/
def UpdateInput (a : Nat → Int) : Prop :=
  (∀ i ∈ [0, 1, 2, 3, 5, 6, 7, 8, 14, 15, 16, 17], |a i| ≤ 2 ^ 62) ∧
    (∀ i ∈ [4, 9, 18], |a i| ≤ 2 ^ 20) ∧ |a 10| + |a 11| ≤ 2 ^ 62 ∧
    |a 12| + |a 13| ≤ 2 ^ 62 ∧ a 14 * a 19 % 2 ^ 62 = 1

/-- One row of the update with the matrix entries `u` and `v`. -/
def UpdateRow (a out : Nat → Int) (u v : Int) : Prop :=
  ∃ md : Int,
    (if a 4 < 0 then u else 0) + (if a 9 < 0 then v else 0) - 2 ^ 62 < md ∧
    md ≤ (if a 4 < 0 then u else 0) + (if a 9 < 0 then v else 0) ∧
    value62 (out 0) (out 1) (out 2) (out 3) (out 4) * 2 ^ 62 =
      u * value62 (a 0) (a 1) (a 2) (a 3) (a 4) + v * value62 (a 5) (a 6) (a 7) (a 8) (a 9) +
        value62 (a 14) (a 15) (a 16) (a 17) (a 18) * md ∧
    (∀ j < 4, 0 ≤ out j ∧ out j < 2 ^ 62) ∧ |out 4| ≤ 2 ^ 23

set_option maxRecDepth 100000 in
/-- The first row gives the new `d`. -/
theorem updateDe62_first (F : Calls) (args : List Word) (length : args.length = 20)
    (input : UpdateInput fun i => (args.getD i 0).toInt) :
    UpdateRow (fun i => (args.getD i 0).toInt)
      (fun j => (updateDe62.extract.eval F args (0 + j)).toInt)
      (args.getD 10 0).toInt (args.getD 11 0).toInt := by
  have trace : Trace F updateDe62.extract 281 args (wordOf F args updateDe62.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args updateDe62.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 20) : (args.getD i 0).toInt = (w i).toInt := by
    rw [trace.arg i (length ▸ lt)]
  have small62 (i : Nat) (mem : i ∈ [0, 1, 2, 3, 5, 6, 7, 8, 14, 15, 16, 17]) (lt : i < 20) :
      -(2 ^ 62) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 62 := by
    rw [← argument i lt]; exact abs_le.mp (input.1 i mem)
  have small20 (i : Nat) (mem : i ∈ [4, 9, 18]) (lt : i < 20) :
      -(2 ^ 20) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 20 := by
    rw [← argument i lt]; exact abs_le.mp (input.2.1 i mem)
  have b0 := small62 0 (by decide) (by decide)
  have b1 := small62 1 (by decide) (by decide)
  have b2 := small62 2 (by decide) (by decide)
  have b3 := small62 3 (by decide) (by decide)
  have b5 := small62 5 (by decide) (by decide)
  have b6 := small62 6 (by decide) (by decide)
  have b7 := small62 7 (by decide) (by decide)
  have b8 := small62 8 (by decide) (by decide)
  have b4 := small20 4 (by decide) (by decide)
  have b9 := small20 9 (by decide) (by decide)
  have b14 := small62 14 (by decide) (by decide)
  have b15 := small62 15 (by decide) (by decide)
  have b16 := small62 16 (by decide) (by decide)
  have b17 := small62 17 (by decide) (by decide)
  have b18 := small20 18 (by decide) (by decide)
  have sum : |(w 10).toInt| + |(w 11).toInt| ≤ 2 ^ 62 := by
    rw [← argument 10 (by decide), ← argument 11 (by decide)]; exact input.2.2.1
  have m10 : -(2 ^ 62) ≤ (w 10).toInt ∧ (w 10).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum)
  have m11 : -(2 ^ 62) ≤ (w 11).toInt ∧ (w 11).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum)
  have inverse : (w 14).toInt * (w 19).toInt % 2 ^ 62 = 1 := by
    rw [← argument 14 (by decide), ← argument 19 (by decide)]; exact input.2.2.2.2
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
    [121, 180, 239, 259, 277]
  have base : (w 32).toInt =
      (if (w 4).toInt < 0 then (w 10).toInt else 0) +
        (if (w 9).toInt < 0 then (w 11).toInt else 0) ∧
      -(2 ^ 62) ≤ (w 32).toInt ∧ (w 32).toInt ≤ 2 ^ 62 := by
    have one : (w 26).toInt = if (w 4).toInt < 0 then (w 10).toInt else 0 := by
      rw [n26, n22]; exact sign_mask _ _
    have two : (w 24).toInt = if (w 9).toInt < 0 then (w 11).toInt else 0 := by
      rw [n24, n21]; exact sign_mask _ _
    have size : -(2 ^ 62) ≤ (w 26).toInt + (w 24).toInt ∧
        (w 26).toInt + (w 24).toInt ≤ 2 ^ 62 := by
      have := le_abs_self (w 10).toInt
      have := neg_abs_le (w 10).toInt
      have := le_abs_self (w 11).toInt
      have := neg_abs_le (w 11).toInt
      have := abs_nonneg (w 10).toInt
      have := abs_nonneg (w 11).toInt
      rw [one, two]; split <;> split <;> omega
    have total : (w 32).toInt = (w 26).toInt + (w 24).toInt := by
      rw [n32]; exact toInt_add_small (by omega) (by omega)
    exact ⟨total.trans (by rw [one, two]), total ▸ size.1, total ▸ size.2⟩
  have p23 : wide128 (w 44) (w 23) = (w 10).toInt * (w 0).toInt := by
    rw [n44, n23]; exact wide_mul _ _
  have p20 : wide128 (w 45) (w 20) = (w 11).toInt * (w 5).toInt := by
    rw [n45, n20]; exact wide_mul _ _
  have pair := wide_step (hi := w 48) (lo := w 29) (c := w 30) p23 p20
    (by rw [n29]; try ac_rfl) (.inl n30) (by rw [n48, n46]; try ac_rfl) (mul_bounds m10 b0)
      (mul_bounds m11 b5) (by decide)
  have low := wide128_low (w 48) (w 29)
  rw [pair.1] at low
  have fix := cancel62 (m := (w 14).toInt) (md := w 40) n35 n38 n39 n40
    ⟨base.2.1, base.2.2⟩ low inverse
  have mdb : -(2 ^ 63) ≤ (w 40).toInt ∧ (w 40).toInt ≤ 2 ^ 63 := by
    have := fix.1
    have := fix.2.1
    have := base.2
    omega
  have p50 : wide128 (w 55) (w 50) = (w 14).toInt * (w 40).toInt := by
    rw [n55, n50]; exact wide_mul _ _
  have zero := wide_step (hi := w 59) (lo := w 53) (c := w 54) pair.1 p50
    (by rw [n53]; try ac_rfl) (.inl n54) (by rw [n59, n57]; try ac_rfl) pair.2 (mul_bounds b14 mdb)
      (by decide)
  have s0 := wide_top (a := w 56) (b := w 60) (lo := w 61) (hi := w 62) zero.1 n56 n60
    (.inl n61) n62 zero.2
  have p67 : wide128 (w 74) (w 67) = (w 1).toInt * (w 10).toInt := by
    rw [n74, n67]; exact wide_mul _ _
  have u1 := wide_step (hi := w 78) (lo := w 73) (c := w 75) s0.1 p67
    (by rw [n73]; try ac_rfl) (.inr n75) (by rw [n78, n77]; try ac_rfl) s0.2 (mul_bounds b1 m10)
      (by decide)
  have p82 : wide128 (w 88) (w 82) = (w 6).toInt * (w 11).toInt := by
    rw [n88, n82]; exact wide_mul _ _
  have v1 := wide_step (hi := w 93) (lo := w 85) (c := w 87) u1.1 p82
    (by rw [n85]; try ac_rfl) (.inr n87) (by rw [n93, n92]; try ac_rfl) u1.2 (mul_bounds b6 m11)
      (by decide)
  have p97 : wide128 (w 101) (w 97) = (w 40).toInt * (w 15).toInt := by
    rw [n101, n97]; exact wide_mul _ _
  have m1 := wide_step (hi := w 106) (lo := w 99) (c := w 100) v1.1 p97
    (by rw [n99]; try ac_rfl) (.inr n100) (by rw [n106, n105]; try ac_rfl) v1.2 (mul_bounds mdb b15)
      (by decide)
  have k1 := wide_skip (x := w 111) (y := w 114) n96 n111 n114 v1.1 m1.1
    (fun h => by rw [h]; exact Int.mul_zero _)
  have low1 := wide128_low (w 114) (w 111)
  rw [k1] at low1
  have r1 : (w 121).toInt = (w 111).toNat % 2 ^ 62 := by
    rw [n121]; exact (toInt_low62 (w 111)).1
  have s1 := wide_top (a := w 119) (b := w 123) (lo := w 126) (hi := w 127) k1 n119 n123
    (.inr n126) n127 m1.2
  have p122 : wide128 (w 132) (w 122) = (w 10).toInt * (w 2).toInt := by
    rw [n132, n122]; exact wide_mul _ _
  have u2 := wide_step (hi := w 137) (lo := w 130) (c := w 131) s1.1 p122
    (by rw [n130]; try ac_rfl) (.inl n131) (by rw [n137, n136]; try ac_rfl) s1.2 (mul_bounds m10 b2)
      (by decide)
  have p139 : wide128 (w 144) (w 139) = (w 11).toInt * (w 7).toInt := by
    rw [n144, n139]; exact wide_mul _ _
  have v2 := wide_step (hi := w 149) (lo := w 142) (c := w 143) u2.1 p139
    (by rw [n142]; try ac_rfl) (.inr n143) (by rw [n149, n148]; try ac_rfl) u2.2 (mul_bounds m11 b7)
      (by decide)
  have p153 : wide128 (w 159) (w 153) = (w 40).toInt * (w 16).toInt := by
    rw [n159, n153]; exact wide_mul _ _
  have m2 := wide_step (hi := w 162) (lo := w 155) (c := w 156) v2.1 p153
    (by rw [n155]; try ac_rfl) (.inr n156) (by rw [n162, n161]; try ac_rfl) v2.2
      (mul_bounds mdb b16) (by decide)
  have k2 := wide_skip (x := w 172) (y := w 167) n152 n172 n167 v2.1 m2.1
    (fun h => by rw [h]; exact Int.mul_zero _)
  have low2 := wide128_low (w 167) (w 172)
  rw [k2] at low2
  have r2 : (w 180).toInt = (w 172).toNat % 2 ^ 62 := by
    rw [n180]; exact (toInt_low62 (w 172)).1
  have s2 := wide_top (a := w 176) (b := w 175) (lo := w 178) (hi := w 182) k2 n176 n175
    (.inr n178) n182 m2.2
  have p184 : wide128 (w 187) (w 184) = (w 10).toInt * (w 3).toInt := by
    rw [n187, n184]; exact wide_mul _ _
  have u3 := wide_step (hi := w 192) (lo := w 188) (c := w 189) s2.1 p184
    (by rw [n188]; try ac_rfl) (.inl n189) (by rw [n192, n191]; try ac_rfl) s2.2 (mul_bounds m10 b3)
      (by decide)
  have p193 : wide128 (w 196) (w 193) = (w 11).toInt * (w 8).toInt := by
    rw [n196, n193]; exact wide_mul _ _
  have v3 := wide_step (hi := w 201) (lo := w 197) (c := w 198) u3.1 p193
    (by rw [n197]; try ac_rfl) (.inr n198) (by rw [n201, n200]; try ac_rfl) u3.2 (mul_bounds m11 b8)
      (by decide)
  have p208 : wide128 (w 214) (w 208) = (w 40).toInt * (w 17).toInt := by
    rw [n214, n208]; exact wide_mul _ _
  have m3 := wide_step (hi := w 217) (lo := w 210) (c := w 211) v3.1 p208
    (by rw [n210]; try ac_rfl) (.inr n211) (by rw [n217, n216]; try ac_rfl) v3.2
      (mul_bounds mdb b17) (by decide)
  have k3 := wide_skip (x := w 222) (y := w 220) n207 n222 n220 v3.1 m3.1
    (fun h => by rw [h]; exact Int.mul_zero _)
  have low3 := wide128_low (w 220) (w 222)
  rw [k3] at low3
  have r3 : (w 239).toInt = (w 222).toNat % 2 ^ 62 := by
    rw [n239]; exact (toInt_low62 (w 222)).1
  have s3 := wide_top (a := w 229) (b := w 230) (lo := w 231) (hi := w 234) k3 n229 n230
    (.inl n231) n234 m3.2
  have p228 : wide128 (w 242) (w 228) = (w 10).toInt * (w 4).toInt := by
    rw [n242, n228]; exact wide_mul _ _
  have u4 := wide_step (hi := w 247) (lo := w 237) (c := w 238) s3.1 p228
    (by rw [n237]; try ac_rfl) (.inl n238) (by rw [n247, n246]; try ac_rfl) s3.2 (mul_bounds m10 b4)
      (by decide)
  have p245 : wide128 (w 251) (w 245) = (w 11).toInt * (w 9).toInt := by
    rw [n251, n245]; exact wide_mul _ _
  have v4 := wide_step (hi := w 255) (lo := w 249) (c := w 250) u4.1 p245
    (by rw [n249]; try ac_rfl) (.inr n250) (by rw [n255, n254]; try ac_rfl) u4.2 (mul_bounds m11 b9)
      (by decide)
  have p256 : wide128 (w 268) (w 256) = (w 40).toInt * (w 18).toInt := by
    rw [n268, n256]; exact wide_mul _ _
  have m4 := wide_step (hi := w 275) (lo := w 258) (c := w 260) v4.1 p256
    (by rw [n258]; try ac_rfl) (.inr n260) (by rw [n275, n274]; try ac_rfl) v4.2
      (mul_bounds mdb b18) (by decide)
  have low4 := wide128_low (w 275) (w 258)
  rw [m4.1] at low4
  have r4 : (w 259).toInt = (w 258).toNat % 2 ^ 62 := by
    rw [n259]; exact (toInt_low62 (w 258)).1
  have size := m4.2
  have s4 := shifted_low (a := w 261) (b := w 276) (lo := w 277) m4.1 n261 n276 (.inr n277)
    ⟨le_trans (by norm_num) size.1, lt_of_le_of_lt size.2 (by norm_num)⟩
  have results : updateDe62.extract.outs =
      [.node 121, .node 180, .node 239,
      .node 259, .node 277, .node 125, .node 181, .node 241, .node 271, .node 281] := by
    decide +kernel
  have o0 : updateDe62.extract.eval F args (0 + 0) = w 121 :=
    trace.out (a := .node 121) (by rw [results]; rfl)
  have o1 : updateDe62.extract.eval F args (0 + 1) = w 180 :=
    trace.out (a := .node 180) (by rw [results]; rfl)
  have o2 : updateDe62.extract.eval F args (0 + 2) = w 239 :=
    trace.out (a := .node 239) (by rw [results]; rfl)
  have o3 : updateDe62.extract.eval F args (0 + 3) = w 259 :=
    trace.out (a := .node 259) (by rw [results]; rfl)
  have o4 : updateDe62.extract.eval F args (0 + 4) = w 277 :=
    trace.out (a := .node 277) (by rw [results]; rfl)
  refine ⟨(w 40).toInt, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [argument 4 (by decide), argument 9 (by decide), argument 10 (by decide),
      argument 11 (by decide), ← base.1]
    exact fix.1
  · simp only [argument 4 (by decide), argument 9 (by decide), argument 10 (by decide),
      argument 11 (by decide), ← base.1]
    exact fix.2.1
  · dsimp only
    simp only [o0, o1, o2, o3, o4, argument _ (show 0 < 20 by decide),
      argument 1 (by decide), argument 2 (by decide), argument 3 (by decide),
      argument 4 (by decide), argument 5 (by decide), argument 6 (by decide),
      argument 7 (by decide), argument 8 (by decide), argument 9 (by decide),
      argument 10 (by decide), argument 11 (by decide), argument 14 (by decide),
      argument 15 (by decide), argument 16 (by decide), argument 17 (by decide),
      argument 18 (by decide)]
    have zero : (w 10).toInt * (w 0).toInt + (w 11).toInt * (w 5).toInt +
        (w 14).toInt * (w 40).toInt =
        2 ^ 62 * (((w 10).toInt * (w 0).toInt + (w 11).toInt * (w 5).toInt +
          (w 14).toInt * (w 40).toInt) / 2 ^ 62) :=
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero fix.2.2)).symm
    rw [s4]
    refine (limbs62 zero (limb_split low1 r1) (limb_split low2 r2) (limb_split low3 r3)
      (limb_split low4 r4)).trans ?_
    simp only [value62]
    ring
  · intro j lt
    have range (x : Word) : 0 ≤ ((x.toNat % 2 ^ 62 : Nat) : Int) ∧
        ((x.toNat % 2 ^ 62 : Nat) : Int) < 2 ^ 62 := by omega
    match j, lt with
    | 0, _ => simp only [o0, r1]; omega
    | 1, _ => simp only [o1, r2]; omega
    | 2, _ => simp only [o2, r3]; omega
    | 3, _ => simp only [o3, r4]; omega
  · dsimp only
    simp only [o4, s4]
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) size.1)
    · exact le_trans (Int.ediv_le_ediv (by norm_num) size.2) (by norm_num)

set_option maxRecDepth 100000 in
/-- The second row gives the new `e`. -/
theorem updateDe62_second (F : Calls) (args : List Word) (length : args.length = 20)
    (input : UpdateInput fun i => (args.getD i 0).toInt) :
    UpdateRow (fun i => (args.getD i 0).toInt)
      (fun j => (updateDe62.extract.eval F args (5 + j)).toInt)
      (args.getD 12 0).toInt (args.getD 13 0).toInt := by
  have trace : Trace F updateDe62.extract 281 args (wordOf F args updateDe62.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args updateDe62.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 20) : (args.getD i 0).toInt = (w i).toInt := by
    rw [trace.arg i (length ▸ lt)]
  have small62 (i : Nat) (mem : i ∈ [0, 1, 2, 3, 5, 6, 7, 8, 14, 15, 16, 17]) (lt : i < 20) :
      -(2 ^ 62) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 62 := by
    rw [← argument i lt]; exact abs_le.mp (input.1 i mem)
  have small20 (i : Nat) (mem : i ∈ [4, 9, 18]) (lt : i < 20) :
      -(2 ^ 20) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 20 := by
    rw [← argument i lt]; exact abs_le.mp (input.2.1 i mem)
  have b0 := small62 0 (by decide) (by decide)
  have b1 := small62 1 (by decide) (by decide)
  have b2 := small62 2 (by decide) (by decide)
  have b3 := small62 3 (by decide) (by decide)
  have b5 := small62 5 (by decide) (by decide)
  have b6 := small62 6 (by decide) (by decide)
  have b7 := small62 7 (by decide) (by decide)
  have b8 := small62 8 (by decide) (by decide)
  have b4 := small20 4 (by decide) (by decide)
  have b9 := small20 9 (by decide) (by decide)
  have b14 := small62 14 (by decide) (by decide)
  have b15 := small62 15 (by decide) (by decide)
  have b16 := small62 16 (by decide) (by decide)
  have b17 := small62 17 (by decide) (by decide)
  have b18 := small20 18 (by decide) (by decide)
  have sum : |(w 12).toInt| + |(w 13).toInt| ≤ 2 ^ 62 := by
    rw [← argument 12 (by decide), ← argument 13 (by decide)]; exact input.2.2.2.1
  have m12 : -(2 ^ 62) ≤ (w 12).toInt ∧ (w 12).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum)
  have m13 : -(2 ^ 62) ≤ (w 13).toInt ∧ (w 13).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum)
  have inverse : (w 14).toInt * (w 19).toInt % 2 ^ 62 = 1 := by
    rw [← argument 14 (by decide), ← argument 19 (by decide)]; exact input.2.2.2.2
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
    [125, 181, 241, 271, 281]
  have base : (w 28).toInt =
      (if (w 4).toInt < 0 then (w 12).toInt else 0) +
        (if (w 9).toInt < 0 then (w 13).toInt else 0) ∧
      -(2 ^ 62) ≤ (w 28).toInt ∧ (w 28).toInt ≤ 2 ^ 62 := by
    have one : (w 27).toInt = if (w 4).toInt < 0 then (w 12).toInt else 0 := by
      rw [n27, n22]; exact sign_mask _ _
    have two : (w 25).toInt = if (w 9).toInt < 0 then (w 13).toInt else 0 := by
      rw [n25, n21]; exact sign_mask _ _
    have size : -(2 ^ 62) ≤ (w 27).toInt + (w 25).toInt ∧
        (w 27).toInt + (w 25).toInt ≤ 2 ^ 62 := by
      have := le_abs_self (w 12).toInt
      have := neg_abs_le (w 12).toInt
      have := le_abs_self (w 13).toInt
      have := neg_abs_le (w 13).toInt
      have := abs_nonneg (w 12).toInt
      have := abs_nonneg (w 13).toInt
      rw [one, two]; split <;> split <;> omega
    have total : (w 28).toInt = (w 27).toInt + (w 25).toInt := by
      rw [n28]; exact toInt_add_small (by omega) (by omega)
    exact ⟨total.trans (by rw [one, two]), total ▸ size.1, total ▸ size.2⟩
  have p33 : wide128 (w 47) (w 33) = (w 12).toInt * (w 0).toInt := by
    rw [n47, n33]; exact wide_mul _ _
  have p31 : wide128 (w 49) (w 31) = (w 13).toInt * (w 5).toInt := by
    rw [n49, n31]; exact wide_mul _ _
  have pair := wide_step (hi := w 52) (lo := w 34) (c := w 36) p33 p31
    (by rw [n34]; try ac_rfl) (.inl n36) (by rw [n52, n51]; try ac_rfl) (mul_bounds m12 b0)
      (mul_bounds m13 b5) (by decide)
  have low := wide128_low (w 52) (w 34)
  rw [pair.1] at low
  have fix := cancel62 (m := (w 14).toInt) (md := w 43) n37 n41 n42 n43
    ⟨base.2.1, base.2.2⟩ low inverse
  have mdb : -(2 ^ 63) ≤ (w 43).toInt ∧ (w 43).toInt ≤ 2 ^ 63 := by
    have := fix.1
    have := fix.2.1
    have := base.2
    omega
  have p58 : wide128 (w 63) (w 58) = (w 43).toInt * (w 14).toInt := by
    rw [n63, n58]; exact wide_mul _ _
  have zero := wide_step (hi := w 69) (lo := w 64) (c := w 65) pair.1 p58
    (by rw [n64]; try ac_rfl) (.inl n65) (by rw [n69, n68]; try ac_rfl) pair.2 (mul_bounds mdb b14)
      (by decide)
  have s0 := wide_top (a := w 66) (b := w 70) (lo := w 71) (hi := w 72) zero.1 n66 n70
    (.inr n71) n72 zero.2
  have p76 : wide128 (w 79) (w 76) = (w 1).toInt * (w 12).toInt := by
    rw [n79, n76]; exact wide_mul _ _
  have u1 := wide_step (hi := w 84) (lo := w 80) (c := w 81) s0.1 p76
    (by rw [n80]; try ac_rfl) (.inr n81) (by rw [n84, n83]; try ac_rfl) s0.2 (mul_bounds b1 m12)
      (by decide)
  have p86 : wide128 (w 91) (w 86) = (w 6).toInt * (w 13).toInt := by
    rw [n91, n86]; exact wide_mul _ _
  have v1 := wide_step (hi := w 95) (lo := w 89) (c := w 90) u1.1 p86
    (by rw [n89]; try ac_rfl) (.inr n90) (by rw [n95, n94]; try ac_rfl) u1.2 (mul_bounds b6 m13)
      (by decide)
  have p98 : wide128 (w 104) (w 98) = (w 43).toInt * (w 15).toInt := by
    rw [n104, n98]; exact wide_mul _ _
  have m1 := wide_step (hi := w 108) (lo := w 102) (c := w 103) v1.1 p98
    (by rw [n102]; try ac_rfl) (.inr n103) (by rw [n108, n107]; try ac_rfl) v1.2
      (mul_bounds mdb b15) (by decide)
  have k1 := wide_skip (x := w 112) (y := w 115) n96 n112 n115 v1.1 m1.1
    (fun h => by rw [h]; exact Int.mul_zero _)
  have low1 := wide128_low (w 115) (w 112)
  rw [k1] at low1
  have r1 : (w 125).toInt = (w 112).toNat % 2 ^ 62 := by
    rw [n125]; exact (toInt_low62 (w 112)).1
  have s1 := wide_top (a := w 120) (b := w 118) (lo := w 124) (hi := w 128) k1 n120 n118
    (.inr n124) n128 m1.2
  have p129 : wide128 (w 135) (w 129) = (w 12).toInt * (w 2).toInt := by
    rw [n135, n129]; exact wide_mul _ _
  have u2 := wide_step (hi := w 140) (lo := w 133) (c := w 134) s1.1 p129
    (by rw [n133]; try ac_rfl) (.inl n134) (by rw [n140, n138]; try ac_rfl) s1.2 (mul_bounds m12 b2)
      (by decide)
  have p141 : wide128 (w 147) (w 141) = (w 13).toInt * (w 7).toInt := by
    rw [n147, n141]; exact wide_mul _ _
  have v2 := wide_step (hi := w 151) (lo := w 145) (c := w 146) u2.1 p141
    (by rw [n145]; try ac_rfl) (.inr n146) (by rw [n151, n150]; try ac_rfl) u2.2 (mul_bounds m13 b7)
      (by decide)
  have p154 : wide128 (w 160) (w 154) = (w 43).toInt * (w 16).toInt := by
    rw [n160, n154]; exact wide_mul _ _
  have m2 := wide_step (hi := w 164) (lo := w 157) (c := w 158) v2.1 p154
    (by rw [n157]; try ac_rfl) (.inr n158) (by rw [n164, n163]; try ac_rfl) v2.2
      (mul_bounds mdb b16) (by decide)
  have k2 := wide_skip (x := w 169) (y := w 166) n152 n169 n166 v2.1 m2.1
    (fun h => by rw [h]; exact Int.mul_zero _)
  have low2 := wide128_low (w 166) (w 169)
  rw [k2] at low2
  have r2 : (w 181).toInt = (w 169).toNat % 2 ^ 62 := by
    rw [n181]; exact (toInt_low62 (w 169)).1
  have s2 := wide_top (a := w 174) (b := w 173) (lo := w 177) (hi := w 183) k2 n174 n173
    (.inr n177) n183 m2.2
  have p179 : wide128 (w 190) (w 179) = (w 12).toInt * (w 3).toInt := by
    rw [n190, n179]; exact wide_mul _ _
  have u3 := wide_step (hi := w 195) (lo := w 185) (c := w 186) s2.1 p179
    (by rw [n185]; try ac_rfl) (.inl n186) (by rw [n195, n194]; try ac_rfl) s2.2 (mul_bounds m12 b3)
      (by decide)
  have p199 : wide128 (w 202) (w 199) = (w 13).toInt * (w 8).toInt := by
    rw [n202, n199]; exact wide_mul _ _
  have v3 := wide_step (hi := w 206) (lo := w 203) (c := w 204) u3.1 p199
    (by rw [n203]; try ac_rfl) (.inr n204) (by rw [n206, n205]; try ac_rfl) u3.2 (mul_bounds m13 b8)
      (by decide)
  have p209 : wide128 (w 215) (w 209) = (w 43).toInt * (w 17).toInt := by
    rw [n215, n209]; exact wide_mul _ _
  have m3 := wide_step (hi := w 219) (lo := w 212) (c := w 213) v3.1 p209
    (by rw [n212]; try ac_rfl) (.inr n213) (by rw [n219, n218]; try ac_rfl) v3.2
      (mul_bounds mdb b17) (by decide)
  have k3 := wide_skip (x := w 225) (y := w 223) n207 n225 n223 v3.1 m3.1
    (fun h => by rw [h]; exact Int.mul_zero _)
  have low3 := wide128_low (w 223) (w 225)
  rw [k3] at low3
  have r3 : (w 241).toInt = (w 225).toNat % 2 ^ 62 := by
    rw [n241]; exact (toInt_low62 (w 225)).1
  have s3 := wide_top (a := w 233) (b := w 232) (lo := w 235) (hi := w 236) k3 n233 n232
    (.inr n235) n236 m3.2
  have p240 : wide128 (w 248) (w 240) = (w 12).toInt * (w 4).toInt := by
    rw [n248, n240]; exact wide_mul _ _
  have u4 := wide_step (hi := w 253) (lo := w 243) (c := w 244) s3.1 p240
    (by rw [n243]; try ac_rfl) (.inl n244) (by rw [n253, n252]; try ac_rfl) s3.2 (mul_bounds m12 b4)
      (by decide)
  have p257 : wide128 (w 262) (w 257) = (w 13).toInt * (w 9).toInt := by
    rw [n262, n257]; exact wide_mul _ _
  have v4 := wide_step (hi := w 267) (lo := w 263) (c := w 264) u4.1 p257
    (by rw [n263]; try ac_rfl) (.inr n264) (by rw [n267, n266]; try ac_rfl) u4.2 (mul_bounds m13 b9)
      (by decide)
  have p265 : wide128 (w 273) (w 265) = (w 43).toInt * (w 18).toInt := by
    rw [n273, n265]; exact wide_mul _ _
  have m4 := wide_step (hi := w 279) (lo := w 269) (c := w 270) v4.1 p265
    (by rw [n269]; try ac_rfl) (.inr n270) (by rw [n279, n278]; try ac_rfl) v4.2
      (mul_bounds mdb b18) (by decide)
  have low4 := wide128_low (w 279) (w 269)
  rw [m4.1] at low4
  have r4 : (w 271).toInt = (w 269).toNat % 2 ^ 62 := by
    rw [n271]; exact (toInt_low62 (w 269)).1
  have size := m4.2
  have s4 := shifted_low (a := w 272) (b := w 280) (lo := w 281) m4.1 n272 n280 (.inl n281)
    ⟨le_trans (by norm_num) size.1, lt_of_le_of_lt size.2 (by norm_num)⟩
  have results : updateDe62.extract.outs =
      [.node 121, .node 180, .node 239,
      .node 259, .node 277, .node 125, .node 181, .node 241, .node 271, .node 281] := by
    decide +kernel
  have o0 : updateDe62.extract.eval F args (5 + 0) = w 125 :=
    trace.out (a := .node 125) (by rw [results]; rfl)
  have o1 : updateDe62.extract.eval F args (5 + 1) = w 181 :=
    trace.out (a := .node 181) (by rw [results]; rfl)
  have o2 : updateDe62.extract.eval F args (5 + 2) = w 241 :=
    trace.out (a := .node 241) (by rw [results]; rfl)
  have o3 : updateDe62.extract.eval F args (5 + 3) = w 271 :=
    trace.out (a := .node 271) (by rw [results]; rfl)
  have o4 : updateDe62.extract.eval F args (5 + 4) = w 281 :=
    trace.out (a := .node 281) (by rw [results]; rfl)
  refine ⟨(w 43).toInt, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [argument 4 (by decide), argument 9 (by decide), argument 12 (by decide),
      argument 13 (by decide), ← base.1]
    exact fix.1
  · simp only [argument 4 (by decide), argument 9 (by decide), argument 12 (by decide),
      argument 13 (by decide), ← base.1]
    exact fix.2.1
  · dsimp only
    simp only [o0, o1, o2, o3, o4, argument _ (show 0 < 20 by decide),
      argument 1 (by decide), argument 2 (by decide), argument 3 (by decide),
      argument 4 (by decide), argument 5 (by decide), argument 6 (by decide),
      argument 7 (by decide), argument 8 (by decide), argument 9 (by decide),
      argument 12 (by decide), argument 13 (by decide), argument 14 (by decide),
      argument 15 (by decide), argument 16 (by decide), argument 17 (by decide),
      argument 18 (by decide)]
    have zero : (w 12).toInt * (w 0).toInt + (w 13).toInt * (w 5).toInt +
        (w 43).toInt * (w 14).toInt =
        2 ^ 62 * (((w 12).toInt * (w 0).toInt + (w 13).toInt * (w 5).toInt +
          (w 43).toInt * (w 14).toInt) / 2 ^ 62) :=
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero
        (by rw [Int.mul_comm (w 43).toInt]; exact fix.2.2))).symm
    rw [s4]
    refine (limbs62 zero (limb_split low1 r1) (limb_split low2 r2) (limb_split low3 r3)
      (limb_split low4 r4)).trans ?_
    simp only [value62]
    ring
  · intro j lt
    have range (x : Word) : 0 ≤ ((x.toNat % 2 ^ 62 : Nat) : Int) ∧
        ((x.toNat % 2 ^ 62 : Nat) : Int) < 2 ^ 62 := by omega
    match j, lt with
    | 0, _ => simp only [o0, r1]; omega
    | 1, _ => simp only [o1, r2]; omega
    | 2, _ => simp only [o2, r3]; omega
    | 3, _ => simp only [o3, r4]; omega
  · dsimp only
    simp only [o4, s4]
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) size.1)
    · exact le_trans (Int.ediv_le_ediv (by norm_num) size.2) (by norm_num)

end BtcLean.Impl.ISA.RV64.CoreSecp
