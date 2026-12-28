import BtcLean.Impl.ISA.RV64.CoreSecp.ModinvHelpers

/-!
  # The update of `f` and `g` in the modular inverse of Bitcoin Core

  `secp256k1_modinv64_update_fg_62_var` applies the matrix of 62 divsteps to `f` and `g`, and
  divides by `2 ^ 62`. It loops over the limbs. The caller gives their number, from one to five,
  so the run of the checker for a given number follows the loop to its end.

  Checked claims:
  * `updateFg1_updates` to `updateFg5_updates`: for each number of limbs, the linked code gives
    both rows of the matrix applied to `f` and `g`, divided by `2 ^ 62`.

  The five proofs have the same form. They were written by a script from the equations that
  `tape_cone` gives.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.Btcd.RiscV (Word)

/-- `secp256k1_modinv64_update_fg_62_var` with `len` limbs. The arguments are the limbs of `f`
and of `g` and the matrix. -/
def updateFg (len : Nat) : Function where
  entry := 0x6a431c
  number := 63
  objects := [{ reg := 11, words := len, read := true, written := true },
    { reg := 12, words := len, read := true, written := true },
    { reg := 13, words := 4, read := true, written := false }]
  scalars := []
  fixed := [(10, len)]
  sp := 2
  frame := 6
  result := none
  kept := saved
  code := modinv64UpdateFg62VarCode
  pools := []
  callees := []
  joins := []

/-- The update with 1 limb. -/
def updateFg1 : Function := updateFg 1
read_function updateFg1 4000

/-- The update with 2 limbs. -/
def updateFg2 : Function := updateFg 2
read_function updateFg2 4000

/-- The update with 3 limbs. -/
def updateFg3 : Function := updateFg 3
read_function updateFg3 4000

/-- The update with 4 limbs. -/
def updateFg4 : Function := updateFg 4
read_function updateFg4 4000

/-- The update with 5 limbs. -/
def updateFg5 : Function := updateFg 5
read_function updateFg5 4000

/-- The number with `n` limbs of 62 bits that begins at the index `s`. -/
def limbsAt (x : Nat → Int) : Nat → Nat → Int
  | _, 0 => 0
  | s, n + 1 => x s + 2 ^ 62 * limbsAt x (s + 1) n

/-- The bounds of the arguments of the update of `f` and `g` with `n` limbs. The low 62 bits of
both rows are zero, as after 62 divsteps. -/
def FgInput (n : Nat) (a : Nat → Int) : Prop :=
  (∀ i < 2 * n, |a i| ≤ 2 ^ 62) ∧ |a (2 * n)| + |a (2 * n + 1)| ≤ 2 ^ 62 ∧
    |a (2 * n + 2)| + |a (2 * n + 3)| ≤ 2 ^ 62 ∧
    (a (2 * n) * a 0 + a (2 * n + 1) * a n) % 2 ^ 62 = 0 ∧
    (a (2 * n + 2) * a 0 + a (2 * n + 3) * a n) % 2 ^ 62 = 0

/-- Both rows of the update with `n` limbs. All limbs but the top ones are below `2 ^ 62`. -/
def FgResult (n : Nat) (a out : Nat → Int) : Prop :=
  limbsAt out 0 n * 2 ^ 62 = a (2 * n) * limbsAt a 0 n + a (2 * n + 1) * limbsAt a n n ∧
    limbsAt out n n * 2 ^ 62 =
      a (2 * n + 2) * limbsAt a 0 n + a (2 * n + 3) * limbsAt a n n ∧
    (∀ j, j + 1 < n → (0 ≤ out j ∧ out j < 2 ^ 62) ∧ 0 ≤ out (n + j) ∧ out (n + j) < 2 ^ 62) ∧
    |out (n - 1)| ≤ 2 ^ 62 + 2 ^ 9 ∧ |out (2 * n - 1)| ≤ 2 ^ 62 + 2 ^ 9

set_option maxRecDepth 100000 in
/-- The update of `f` and `g` with 1 limb. -/
theorem updateFg1_updates (F : Calls) (args : List Word) (length : args.length = 6)
    (input : FgInput 1 fun i => (args.getD i 0).toInt) :
    FgResult 1 (fun i => (args.getD i 0).toInt)
      (fun j => (updateFg1.extract.eval F args j).toInt) := by
  have trace : Trace F updateFg1.extract 27 args (wordOf F args updateFg1.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args updateFg1.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 6) : (args.getD i 0).toInt = (w i).toInt := by
    rw [trace.arg i (length ▸ lt)]
  obtain ⟨limbs, first, second, zero1, zero2⟩ := input
  have small (i : Nat) (lt : i < 2) : -(2 ^ 62) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 62 := by
    rw [← argument i (by omega)]; exact abs_le.mp (limbs i lt)
  have b0 := small 0 (by decide)
  have b1 := small 1 (by decide)
  have sum2 : |(w 2).toInt| + |(w 3).toInt| ≤ 2 ^ 62 := by
    rw [← argument 2 (by decide), ← argument 3 (by decide)]; exact first
  have m2 : -(2 ^ 62) ≤ (w 2).toInt ∧ (w 2).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum2)
  have m3 : -(2 ^ 62) ≤ (w 3).toInt ∧ (w 3).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum2)
  replace zero1 : ((w 2).toInt * (w 0).toInt + (w 3).toInt * (w 1).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 2 (by decide), ← argument 3 (by decide), ← argument 0 (by decide),
      ← argument 1 (by decide)]
    exact zero1
  have sum4 : |(w 4).toInt| + |(w 5).toInt| ≤ 2 ^ 62 := by
    rw [← argument 4 (by decide), ← argument 5 (by decide)]; exact second
  have m4 : -(2 ^ 62) ≤ (w 4).toInt ∧ (w 4).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum4)
  have m5 : -(2 ^ 62) ≤ (w 5).toInt ∧ (w 5).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum4)
  replace zero2 : ((w 4).toInt * (w 0).toInt + (w 5).toInt * (w 1).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 4 (by decide), ← argument 5 (by decide), ← argument 0 (by decide),
      ← argument 1 (by decide)]
    exact zero2
  tape_cone trace [0, 1, 2, 3, 4, 5] [22, 27]
  have p6 : wide128 (w 17) (w 6) = (w 2).toInt * (w 0).toInt := by
    rw [n17, n6]; exact wide_mul _ _
  have p7 : wide128 (w 13) (w 7) = (w 3).toInt * (w 1).toInt := by
    rw [n13, n7]; exact wide_mul _ _
  have f0 := wide_step (hi := w 20) (lo := w 9) (c := w 10) p6 p7
    (by rw [n9]; try ac_rfl) (.inl n10) (by rw [n20, n19]; try ac_rfl) (mul_bounds m2 b0)
    (mul_bounds m3 b1) (by norm_num)
  have frow := row_bounds (f := (w 0).toInt) (g := (w 1).toInt) sum2
    (abs_le.mpr b0) (abs_le.mpr b1)
  have fsize : -(2 ^ 124 + 2 ^ 70) ≤ (w 2).toInt * (w 0).toInt + (w 3).toInt * (w 1).toInt ∧
      (w 2).toInt * (w 0).toInt + (w 3).toInt * (w 1).toInt ≤ 2 ^ 124 + 2 ^ 70 :=
    ⟨le_trans (by norm_num) frow.1, le_trans frow.2 (by norm_num)⟩
  have ftop := shifted_low (a := w 11) (b := w 21) (lo := w 22) f0.1 n11 n21 (.inr n22)
    fsize
  have p12 : wide128 (w 23) (w 12) = (w 4).toInt * (w 0).toInt := by
    rw [n23, n12]; exact wide_mul _ _
  have p8 : wide128 (w 18) (w 8) = (w 5).toInt * (w 1).toInt := by
    rw [n18, n8]; exact wide_mul _ _
  have g0 := wide_step (hi := w 25) (lo := w 14) (c := w 15) p12 p8
    (by rw [n14]; try ac_rfl) (.inl n15) (by rw [n25, n24]; try ac_rfl) (mul_bounds m4 b0)
    (mul_bounds m5 b1) (by norm_num)
  have grow := row_bounds (f := (w 0).toInt) (g := (w 1).toInt) sum4
    (abs_le.mpr b0) (abs_le.mpr b1)
  have gsize : -(2 ^ 124 + 2 ^ 70) ≤ (w 4).toInt * (w 0).toInt + (w 5).toInt * (w 1).toInt ∧
      (w 4).toInt * (w 0).toInt + (w 5).toInt * (w 1).toInt ≤ 2 ^ 124 + 2 ^ 70 :=
    ⟨le_trans (by norm_num) grow.1, le_trans grow.2 (by norm_num)⟩
  have gtop := shifted_low (a := w 16) (b := w 26) (lo := w 27) g0.1 n16 n26 (.inl n27)
    gsize
  have results : updateFg1.extract.outs =
      [.node 22, .node 27] := by
    decide +kernel
  have o0 : updateFg1.extract.eval F args 0 = w 22 :=
    trace.out (a := .node 22) (by rw [results]; rfl)
  have o1 : updateFg1.extract.eval F args 1 = w 27 :=
    trace.out (a := .node 27) (by rw [results]; rfl)
  refine ⟨?_, ?_, fun j lt => ?_, ?_, ?_⟩
  · simp only [limbsAt, o0, argument 0 (by decide), argument 1 (by decide), argument 2 (by decide),
    argument 3 (by decide), ftop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero1)).symm
    linear_combination (-1 : Int) * e0
  · simp only [limbsAt, o1, argument 0 (by decide), argument 1 (by decide), argument 4 (by decide),
    argument 5 (by decide), gtop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero2)).symm
    linear_combination (-1 : Int) * e0
  · have range (x : Word) : 0 ≤ ((x.toNat % 2 ^ 62 : Nat) : Int) ∧
        ((x.toNat % 2 ^ 62 : Nat) : Int) < 2 ^ 62 := by omega
    exact absurd lt (by omega)
  · change |(updateFg1.extract.eval F args 0).toInt| ≤ _
    rw [o0, ftop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) fsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) fsize.2) (by norm_num)⟩
  · change |(updateFg1.extract.eval F args 1).toInt| ≤ _
    rw [o1, gtop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) gsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) gsize.2) (by norm_num)⟩

set_option maxRecDepth 100000 in
/-- The update of `f` and `g` with 2 limbs. -/
theorem updateFg2_updates (F : Calls) (args : List Word) (length : args.length = 8)
    (input : FgInput 2 fun i => (args.getD i 0).toInt) :
    FgResult 2 (fun i => (args.getD i 0).toInt)
      (fun j => (updateFg2.extract.eval F args j).toInt) := by
  have trace : Trace F updateFg2.extract 65 args (wordOf F args updateFg2.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args updateFg2.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 8) : (args.getD i 0).toInt = (w i).toInt := by
    rw [trace.arg i (length ▸ lt)]
  obtain ⟨limbs, first, second, zero1, zero2⟩ := input
  have small (i : Nat) (lt : i < 4) : -(2 ^ 62) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 62 := by
    rw [← argument i (by omega)]; exact abs_le.mp (limbs i lt)
  have b0 := small 0 (by decide)
  have b1 := small 1 (by decide)
  have b2 := small 2 (by decide)
  have b3 := small 3 (by decide)
  have sum4 : |(w 4).toInt| + |(w 5).toInt| ≤ 2 ^ 62 := by
    rw [← argument 4 (by decide), ← argument 5 (by decide)]; exact first
  have m4 : -(2 ^ 62) ≤ (w 4).toInt ∧ (w 4).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum4)
  have m5 : -(2 ^ 62) ≤ (w 5).toInt ∧ (w 5).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum4)
  replace zero1 : ((w 4).toInt * (w 0).toInt + (w 5).toInt * (w 2).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 4 (by decide), ← argument 5 (by decide), ← argument 0 (by decide),
      ← argument 2 (by decide)]
    exact zero1
  have sum6 : |(w 6).toInt| + |(w 7).toInt| ≤ 2 ^ 62 := by
    rw [← argument 6 (by decide), ← argument 7 (by decide)]; exact second
  have m6 : -(2 ^ 62) ≤ (w 6).toInt ∧ (w 6).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum6)
  have m7 : -(2 ^ 62) ≤ (w 7).toInt ∧ (w 7).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum6)
  replace zero2 : ((w 6).toInt * (w 0).toInt + (w 7).toInt * (w 2).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 6 (by decide), ← argument 7 (by decide), ← argument 0 (by decide),
      ← argument 2 (by decide)]
    exact zero2
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7] [47, 60, 51, 64]
  have p8 : wide128 (w 19) (w 8) = (w 4).toInt * (w 0).toInt := by
    rw [n19, n8]; exact wide_mul _ _
  have p9 : wide128 (w 15) (w 9) = (w 5).toInt * (w 2).toInt := by
    rw [n15, n9]; exact wide_mul _ _
  have f0 := wide_step (hi := w 22) (lo := w 11) (c := w 12) p8 p9
    (by rw [n11]; try ac_rfl) (.inl n12) (by rw [n22, n21]; try ac_rfl) (mul_bounds m4 b0)
    (mul_bounds m5 b2) (by norm_num)
  have fs1 := wide_top (a := w 13) (b := w 23) (lo := w 24) (hi := w 30) f0.1 n13 n23
    (.inr n24) n30 f0.2
  have p32 : wide128 (w 36) (w 32) = (w 4).toInt * (w 1).toInt := by
    rw [n36, n32]; exact wide_mul _ _
  have fu1 := wide_step (hi := w 41) (lo := w 33) (c := w 35) fs1.1 p32
    (by rw [n33]; try ac_rfl) (.inl n35) (by rw [n41, n39]; try ac_rfl) fs1.2
    (mul_bounds m4 b1) (by norm_num)
  have p42 : wide128 (w 52) (w 42) = (w 5).toInt * (w 3).toInt := by
    rw [n52, n42]; exact wide_mul _ _
  have fv1 := wide_step (hi := w 57) (lo := w 46) (c := w 48) fu1.1 p42
    (by rw [n46]; try ac_rfl) (.inr n48) (by rw [n57, n56]; try ac_rfl) fu1.2
    (mul_bounds m5 b3) (by norm_num)
  have flow1 := wide128_low (w 57) (w 46)
  rw [fv1.1] at flow1
  have fr1 : (w 47).toInt = (w 46).toNat % 2 ^ 62 := by
    rw [n47]; exact (toInt_low62 (w 46)).1
  have frow := row_bounds (f := (w 1).toInt) (g := (w 3).toInt) sum4
    (abs_le.mpr b1) (abs_le.mpr b3)
  have fsize := (fun (c : Int) (h : -(2 ^ 70) ≤ c ∧ c ≤ 2 ^ 70) =>
    (⟨by have := frow.1; omega, by have := frow.2; omega⟩ :
      -(2 ^ 124 + 2 ^ 70) ≤ c + (w 4).toInt * (w 1).toInt + (w 5).toInt * (w 3).toInt ∧
        c + (w 4).toInt * (w 1).toInt + (w 5).toInt * (w 3).toInt ≤ 2 ^ 124 + 2 ^ 70)) _
    ⟨le_trans (by norm_num) fs1.2.1, le_trans fs1.2.2 (by norm_num)⟩
  have ftop := shifted_low (a := w 49) (b := w 58) (lo := w 60) fv1.1 n49 n58 (.inr n60)
    fsize
  have p14 : wide128 (w 25) (w 14) = (w 6).toInt * (w 0).toInt := by
    rw [n25, n14]; exact wide_mul _ _
  have p10 : wide128 (w 20) (w 10) = (w 7).toInt * (w 2).toInt := by
    rw [n20, n10]; exact wide_mul _ _
  have g0 := wide_step (hi := w 27) (lo := w 16) (c := w 17) p14 p10
    (by rw [n16]; try ac_rfl) (.inl n17) (by rw [n27, n26]; try ac_rfl) (mul_bounds m6 b0)
    (mul_bounds m7 b2) (by norm_num)
  have gs1 := wide_top (a := w 18) (b := w 28) (lo := w 29) (hi := w 31) g0.1 n18 n28
    (.inl n29) n31 g0.2
  have p34 : wide128 (w 40) (w 34) = (w 6).toInt * (w 1).toInt := by
    rw [n40, n34]; exact wide_mul _ _
  have gu1 := wide_step (hi := w 44) (lo := w 37) (c := w 38) gs1.1 p34
    (by rw [n37]; try ac_rfl) (.inl n38) (by rw [n44, n43]; try ac_rfl) gs1.2
    (mul_bounds m6 b1) (by norm_num)
  have p45 : wide128 (w 55) (w 45) = (w 7).toInt * (w 3).toInt := by
    rw [n55, n45]; exact wide_mul _ _
  have gv1 := wide_step (hi := w 62) (lo := w 50) (c := w 53) gu1.1 p45
    (by rw [n50]; try ac_rfl) (.inr n53) (by rw [n62, n61]; try ac_rfl) gu1.2
    (mul_bounds m7 b3) (by norm_num)
  have glow1 := wide128_low (w 62) (w 50)
  rw [gv1.1] at glow1
  have gr1 : (w 51).toInt = (w 50).toNat % 2 ^ 62 := by
    rw [n51]; exact (toInt_low62 (w 50)).1
  have grow := row_bounds (f := (w 1).toInt) (g := (w 3).toInt) sum6
    (abs_le.mpr b1) (abs_le.mpr b3)
  have gsize := (fun (c : Int) (h : -(2 ^ 70) ≤ c ∧ c ≤ 2 ^ 70) =>
    (⟨by have := grow.1; omega, by have := grow.2; omega⟩ :
      -(2 ^ 124 + 2 ^ 70) ≤ c + (w 6).toInt * (w 1).toInt + (w 7).toInt * (w 3).toInt ∧
        c + (w 6).toInt * (w 1).toInt + (w 7).toInt * (w 3).toInt ≤ 2 ^ 124 + 2 ^ 70)) _
    ⟨le_trans (by norm_num) gs1.2.1, le_trans gs1.2.2 (by norm_num)⟩
  have gtop := shifted_low (a := w 54) (b := w 63) (lo := w 64) gv1.1 n54 n63 (.inl n64)
    gsize
  have results : updateFg2.extract.outs =
      [.node 47, .node 60, .node 51, .node 64] := by
    decide +kernel
  have o0 : updateFg2.extract.eval F args 0 = w 47 :=
    trace.out (a := .node 47) (by rw [results]; rfl)
  have o1 : updateFg2.extract.eval F args 1 = w 60 :=
    trace.out (a := .node 60) (by rw [results]; rfl)
  have o2 : updateFg2.extract.eval F args 2 = w 51 :=
    trace.out (a := .node 51) (by rw [results]; rfl)
  have o3 : updateFg2.extract.eval F args 3 = w 64 :=
    trace.out (a := .node 64) (by rw [results]; rfl)
  refine ⟨?_, ?_, fun j lt => ?_, ?_, ?_⟩
  · simp only [limbsAt, Nat.reduceAdd, o0, o1, argument 0 (by decide), argument 1 (by decide),
    argument 2 (by decide), argument 3 (by decide), argument 4 (by decide), argument 5 (by decide),
    ftop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero1)).symm
    have e1 := limb_split flow1 fr1
    linear_combination (-1 : Int) * e0 - 2 ^ 62 * e1
  · simp only [limbsAt, Nat.reduceAdd, o2, o3, argument 0 (by decide), argument 1 (by decide),
    argument 2 (by decide), argument 3 (by decide), argument 6 (by decide), argument 7 (by decide),
    gtop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero2)).symm
    have e1 := limb_split glow1 gr1
    linear_combination (-1 : Int) * e0 - 2 ^ 62 * e1
  · have range (x : Word) : 0 ≤ ((x.toNat % 2 ^ 62 : Nat) : Int) ∧
        ((x.toNat % 2 ^ 62 : Nat) : Int) < 2 ^ 62 := by omega
    match j, lt with
    | 0, _ => simp only [Nat.reduceAdd, o0, o2, fr1, gr1]; omega
    | j + 1, lt => exact absurd lt (by omega)
  · change |(updateFg2.extract.eval F args 1).toInt| ≤ _
    rw [o1, ftop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) fsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) fsize.2) (by norm_num)⟩
  · change |(updateFg2.extract.eval F args 3).toInt| ≤ _
    rw [o3, gtop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) gsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) gsize.2) (by norm_num)⟩

set_option maxRecDepth 100000 in
/-- The update of `f` and `g` with 3 limbs. -/
theorem updateFg3_updates (F : Calls) (args : List Word) (length : args.length = 10)
    (input : FgInput 3 fun i => (args.getD i 0).toInt) :
    FgResult 3 (fun i => (args.getD i 0).toInt)
      (fun j => (updateFg3.extract.eval F args j).toInt) := by
  have trace : Trace F updateFg3.extract 101 args (wordOf F args updateFg3.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args updateFg3.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 10) : (args.getD i 0).toInt = (w i).toInt := by
    rw [trace.arg i (length ▸ lt)]
  obtain ⟨limbs, first, second, zero1, zero2⟩ := input
  have small (i : Nat) (lt : i < 6) : -(2 ^ 62) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 62 := by
    rw [← argument i (by omega)]; exact abs_le.mp (limbs i lt)
  have b0 := small 0 (by decide)
  have b1 := small 1 (by decide)
  have b2 := small 2 (by decide)
  have b3 := small 3 (by decide)
  have b4 := small 4 (by decide)
  have b5 := small 5 (by decide)
  have sum6 : |(w 6).toInt| + |(w 7).toInt| ≤ 2 ^ 62 := by
    rw [← argument 6 (by decide), ← argument 7 (by decide)]; exact first
  have m6 : -(2 ^ 62) ≤ (w 6).toInt ∧ (w 6).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum6)
  have m7 : -(2 ^ 62) ≤ (w 7).toInt ∧ (w 7).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum6)
  replace zero1 : ((w 6).toInt * (w 0).toInt + (w 7).toInt * (w 3).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 6 (by decide), ← argument 7 (by decide), ← argument 0 (by decide),
      ← argument 3 (by decide)]
    exact zero1
  have sum8 : |(w 8).toInt| + |(w 9).toInt| ≤ 2 ^ 62 := by
    rw [← argument 8 (by decide), ← argument 9 (by decide)]; exact second
  have m8 : -(2 ^ 62) ≤ (w 8).toInt ∧ (w 8).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum8)
  have m9 : -(2 ^ 62) ≤ (w 9).toInt ∧ (w 9).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum8)
  replace zero2 : ((w 8).toInt * (w 0).toInt + (w 9).toInt * (w 3).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 8 (by decide), ← argument 9 (by decide), ← argument 0 (by decide),
      ← argument 3 (by decide)]
    exact zero2
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [49, 83, 96, 53, 87, 100]
  have p10 : wide128 (w 21) (w 10) = (w 6).toInt * (w 0).toInt := by
    rw [n21, n10]; exact wide_mul _ _
  have p11 : wide128 (w 17) (w 11) = (w 7).toInt * (w 3).toInt := by
    rw [n17, n11]; exact wide_mul _ _
  have f0 := wide_step (hi := w 24) (lo := w 13) (c := w 14) p10 p11
    (by rw [n13]; try ac_rfl) (.inl n14) (by rw [n24, n23]; try ac_rfl) (mul_bounds m6 b0)
    (mul_bounds m7 b3) (by norm_num)
  have fs1 := wide_top (a := w 15) (b := w 25) (lo := w 26) (hi := w 32) f0.1 n15 n25
    (.inr n26) n32 f0.2
  have p34 : wide128 (w 38) (w 34) = (w 6).toInt * (w 1).toInt := by
    rw [n38, n34]; exact wide_mul _ _
  have fu1 := wide_step (hi := w 43) (lo := w 35) (c := w 37) fs1.1 p34
    (by rw [n35]; try ac_rfl) (.inl n37) (by rw [n43, n41]; try ac_rfl) fs1.2
    (mul_bounds m6 b1) (by norm_num)
  have p44 : wide128 (w 54) (w 44) = (w 7).toInt * (w 4).toInt := by
    rw [n54, n44]; exact wide_mul _ _
  have fv1 := wide_step (hi := w 59) (lo := w 48) (c := w 50) fu1.1 p44
    (by rw [n48]; try ac_rfl) (.inr n50) (by rw [n59, n58]; try ac_rfl) fu1.2
    (mul_bounds m7 b4) (by norm_num)
  have flow1 := wide128_low (w 59) (w 48)
  rw [fv1.1] at flow1
  have fr1 : (w 49).toInt = (w 48).toNat % 2 ^ 62 := by
    rw [n49]; exact (toInt_low62 (w 48)).1
  have fs2 := wide_top (a := w 51) (b := w 60) (lo := w 62) (hi := w 61) fv1.1 n51 n60
    (.inr n62) n61 fv1.2
  have p68 : wide128 (w 72) (w 68) = (w 6).toInt * (w 2).toInt := by
    rw [n72, n68]; exact wide_mul _ _
  have fu2 := wide_step (hi := w 77) (lo := w 69) (c := w 71) fs2.1 p68
    (by rw [n69]; try ac_rfl) (.inl n71) (by rw [n77, n75]; try ac_rfl) fs2.2
    (mul_bounds m6 b2) (by norm_num)
  have p78 : wide128 (w 88) (w 78) = (w 7).toInt * (w 5).toInt := by
    rw [n88, n78]; exact wide_mul _ _
  have fv2 := wide_step (hi := w 93) (lo := w 82) (c := w 84) fu2.1 p78
    (by rw [n82]; try ac_rfl) (.inr n84) (by rw [n93, n92]; try ac_rfl) fu2.2
    (mul_bounds m7 b5) (by norm_num)
  have flow2 := wide128_low (w 93) (w 82)
  rw [fv2.1] at flow2
  have fr2 : (w 83).toInt = (w 82).toNat % 2 ^ 62 := by
    rw [n83]; exact (toInt_low62 (w 82)).1
  have frow := row_bounds (f := (w 2).toInt) (g := (w 5).toInt) sum6
    (abs_le.mpr b2) (abs_le.mpr b5)
  have fsize := (fun (c : Int) (h : -(2 ^ 70) ≤ c ∧ c ≤ 2 ^ 70) =>
    (⟨by have := frow.1; omega, by have := frow.2; omega⟩ :
      -(2 ^ 124 + 2 ^ 70) ≤ c + (w 6).toInt * (w 2).toInt + (w 7).toInt * (w 5).toInt ∧
        c + (w 6).toInt * (w 2).toInt + (w 7).toInt * (w 5).toInt ≤ 2 ^ 124 + 2 ^ 70)) _
    ⟨le_trans (by norm_num) fs2.2.1, le_trans fs2.2.2 (by norm_num)⟩
  have ftop := shifted_low (a := w 85) (b := w 94) (lo := w 96) fv2.1 n85 n94 (.inr n96)
    fsize
  have p16 : wide128 (w 27) (w 16) = (w 8).toInt * (w 0).toInt := by
    rw [n27, n16]; exact wide_mul _ _
  have p12 : wide128 (w 22) (w 12) = (w 9).toInt * (w 3).toInt := by
    rw [n22, n12]; exact wide_mul _ _
  have g0 := wide_step (hi := w 29) (lo := w 18) (c := w 19) p16 p12
    (by rw [n18]; try ac_rfl) (.inl n19) (by rw [n29, n28]; try ac_rfl) (mul_bounds m8 b0)
    (mul_bounds m9 b3) (by norm_num)
  have gs1 := wide_top (a := w 20) (b := w 30) (lo := w 31) (hi := w 33) g0.1 n20 n30
    (.inl n31) n33 g0.2
  have p36 : wide128 (w 42) (w 36) = (w 8).toInt * (w 1).toInt := by
    rw [n42, n36]; exact wide_mul _ _
  have gu1 := wide_step (hi := w 46) (lo := w 39) (c := w 40) gs1.1 p36
    (by rw [n39]; try ac_rfl) (.inl n40) (by rw [n46, n45]; try ac_rfl) gs1.2
    (mul_bounds m8 b1) (by norm_num)
  have p47 : wide128 (w 57) (w 47) = (w 9).toInt * (w 4).toInt := by
    rw [n57, n47]; exact wide_mul _ _
  have gv1 := wide_step (hi := w 64) (lo := w 52) (c := w 55) gu1.1 p47
    (by rw [n52]; try ac_rfl) (.inr n55) (by rw [n64, n63]; try ac_rfl) gu1.2
    (mul_bounds m9 b4) (by norm_num)
  have glow1 := wide128_low (w 64) (w 52)
  rw [gv1.1] at glow1
  have gr1 : (w 53).toInt = (w 52).toNat % 2 ^ 62 := by
    rw [n53]; exact (toInt_low62 (w 52)).1
  have gs2 := wide_top (a := w 56) (b := w 65) (lo := w 66) (hi := w 67) gv1.1 n56 n65
    (.inl n66) n67 gv1.2
  have p70 : wide128 (w 76) (w 70) = (w 8).toInt * (w 2).toInt := by
    rw [n76, n70]; exact wide_mul _ _
  have gu2 := wide_step (hi := w 80) (lo := w 73) (c := w 74) gs2.1 p70
    (by rw [n73]; try ac_rfl) (.inl n74) (by rw [n80, n79]; try ac_rfl) gs2.2
    (mul_bounds m8 b2) (by norm_num)
  have p81 : wide128 (w 91) (w 81) = (w 9).toInt * (w 5).toInt := by
    rw [n91, n81]; exact wide_mul _ _
  have gv2 := wide_step (hi := w 98) (lo := w 86) (c := w 89) gu2.1 p81
    (by rw [n86]; try ac_rfl) (.inr n89) (by rw [n98, n97]; try ac_rfl) gu2.2
    (mul_bounds m9 b5) (by norm_num)
  have glow2 := wide128_low (w 98) (w 86)
  rw [gv2.1] at glow2
  have gr2 : (w 87).toInt = (w 86).toNat % 2 ^ 62 := by
    rw [n87]; exact (toInt_low62 (w 86)).1
  have grow := row_bounds (f := (w 2).toInt) (g := (w 5).toInt) sum8
    (abs_le.mpr b2) (abs_le.mpr b5)
  have gsize := (fun (c : Int) (h : -(2 ^ 70) ≤ c ∧ c ≤ 2 ^ 70) =>
    (⟨by have := grow.1; omega, by have := grow.2; omega⟩ :
      -(2 ^ 124 + 2 ^ 70) ≤ c + (w 8).toInt * (w 2).toInt + (w 9).toInt * (w 5).toInt ∧
        c + (w 8).toInt * (w 2).toInt + (w 9).toInt * (w 5).toInt ≤ 2 ^ 124 + 2 ^ 70)) _
    ⟨le_trans (by norm_num) gs2.2.1, le_trans gs2.2.2 (by norm_num)⟩
  have gtop := shifted_low (a := w 90) (b := w 99) (lo := w 100) gv2.1 n90 n99 (.inl n100)
    gsize
  have results : updateFg3.extract.outs =
      [.node 49, .node 83, .node 96, .node 53, .node 87, .node 100] := by
    decide +kernel
  have o0 : updateFg3.extract.eval F args 0 = w 49 :=
    trace.out (a := .node 49) (by rw [results]; rfl)
  have o1 : updateFg3.extract.eval F args 1 = w 83 :=
    trace.out (a := .node 83) (by rw [results]; rfl)
  have o2 : updateFg3.extract.eval F args 2 = w 96 :=
    trace.out (a := .node 96) (by rw [results]; rfl)
  have o3 : updateFg3.extract.eval F args 3 = w 53 :=
    trace.out (a := .node 53) (by rw [results]; rfl)
  have o4 : updateFg3.extract.eval F args 4 = w 87 :=
    trace.out (a := .node 87) (by rw [results]; rfl)
  have o5 : updateFg3.extract.eval F args 5 = w 100 :=
    trace.out (a := .node 100) (by rw [results]; rfl)
  refine ⟨?_, ?_, fun j lt => ?_, ?_, ?_⟩
  · simp only [limbsAt, Nat.reduceAdd, o0, o1, o2, argument 0 (by decide), argument 1 (by decide),
    argument 2 (by decide), argument 3 (by decide), argument 4 (by decide), argument 5 (by decide),
    argument 6 (by decide), argument 7 (by decide), ftop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero1)).symm
    have e1 := limb_split flow1 fr1
    have e2 := limb_split flow2 fr2
    linear_combination (-1 : Int) * e0 - 2 ^ 62 * e1 - 2 ^ 124 * e2
  · simp only [limbsAt, Nat.reduceAdd, o3, o4, o5, argument 0 (by decide), argument 1 (by decide),
    argument 2 (by decide), argument 3 (by decide), argument 4 (by decide), argument 5 (by decide),
    argument 8 (by decide), argument 9 (by decide), gtop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero2)).symm
    have e1 := limb_split glow1 gr1
    have e2 := limb_split glow2 gr2
    linear_combination (-1 : Int) * e0 - 2 ^ 62 * e1 - 2 ^ 124 * e2
  · have range (x : Word) : 0 ≤ ((x.toNat % 2 ^ 62 : Nat) : Int) ∧
        ((x.toNat % 2 ^ 62 : Nat) : Int) < 2 ^ 62 := by omega
    match j, lt with
    | 0, _ => simp only [Nat.reduceAdd, o0, o3, fr1, gr1]; omega
    | 1, _ => simp only [Nat.reduceAdd, o1, o4, fr2, gr2]; omega
    | j + 2, lt => exact absurd lt (by omega)
  · change |(updateFg3.extract.eval F args 2).toInt| ≤ _
    rw [o2, ftop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) fsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) fsize.2) (by norm_num)⟩
  · change |(updateFg3.extract.eval F args 5).toInt| ≤ _
    rw [o5, gtop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) gsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) gsize.2) (by norm_num)⟩

set_option maxRecDepth 100000 in
/-- The update of `f` and `g` with 4 limbs. -/
theorem updateFg4_updates (F : Calls) (args : List Word) (length : args.length = 12)
    (input : FgInput 4 fun i => (args.getD i 0).toInt) :
    FgResult 4 (fun i => (args.getD i 0).toInt)
      (fun j => (updateFg4.extract.eval F args j).toInt) := by
  have trace : Trace F updateFg4.extract 137 args (wordOf F args updateFg4.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args updateFg4.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 12) : (args.getD i 0).toInt = (w i).toInt := by
    rw [trace.arg i (length ▸ lt)]
  obtain ⟨limbs, first, second, zero1, zero2⟩ := input
  have small (i : Nat) (lt : i < 8) : -(2 ^ 62) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 62 := by
    rw [← argument i (by omega)]; exact abs_le.mp (limbs i lt)
  have b0 := small 0 (by decide)
  have b1 := small 1 (by decide)
  have b2 := small 2 (by decide)
  have b3 := small 3 (by decide)
  have b4 := small 4 (by decide)
  have b5 := small 5 (by decide)
  have b6 := small 6 (by decide)
  have b7 := small 7 (by decide)
  have sum8 : |(w 8).toInt| + |(w 9).toInt| ≤ 2 ^ 62 := by
    rw [← argument 8 (by decide), ← argument 9 (by decide)]; exact first
  have m8 : -(2 ^ 62) ≤ (w 8).toInt ∧ (w 8).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum8)
  have m9 : -(2 ^ 62) ≤ (w 9).toInt ∧ (w 9).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum8)
  replace zero1 : ((w 8).toInt * (w 0).toInt + (w 9).toInt * (w 4).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 8 (by decide), ← argument 9 (by decide), ← argument 0 (by decide),
      ← argument 4 (by decide)]
    exact zero1
  have sum10 : |(w 10).toInt| + |(w 11).toInt| ≤ 2 ^ 62 := by
    rw [← argument 10 (by decide), ← argument 11 (by decide)]; exact second
  have m10 : -(2 ^ 62) ≤ (w 10).toInt ∧ (w 10).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum10)
  have m11 : -(2 ^ 62) ≤ (w 11).toInt ∧ (w 11).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum10)
  replace zero2 : ((w 10).toInt * (w 0).toInt + (w 11).toInt * (w 4).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 10 (by decide), ← argument 11 (by decide), ← argument 0 (by decide),
      ← argument 4 (by decide)]
    exact zero2
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [51, 85, 119, 132, 55, 89, 123, 136]
  have p12 : wide128 (w 23) (w 12) = (w 8).toInt * (w 0).toInt := by
    rw [n23, n12]; exact wide_mul _ _
  have p13 : wide128 (w 19) (w 13) = (w 9).toInt * (w 4).toInt := by
    rw [n19, n13]; exact wide_mul _ _
  have f0 := wide_step (hi := w 26) (lo := w 15) (c := w 16) p12 p13
    (by rw [n15]; try ac_rfl) (.inl n16) (by rw [n26, n25]; try ac_rfl) (mul_bounds m8 b0)
    (mul_bounds m9 b4) (by norm_num)
  have fs1 := wide_top (a := w 17) (b := w 27) (lo := w 28) (hi := w 34) f0.1 n17 n27
    (.inr n28) n34 f0.2
  have p36 : wide128 (w 40) (w 36) = (w 8).toInt * (w 1).toInt := by
    rw [n40, n36]; exact wide_mul _ _
  have fu1 := wide_step (hi := w 45) (lo := w 37) (c := w 39) fs1.1 p36
    (by rw [n37]; try ac_rfl) (.inl n39) (by rw [n45, n43]; try ac_rfl) fs1.2
    (mul_bounds m8 b1) (by norm_num)
  have p46 : wide128 (w 56) (w 46) = (w 9).toInt * (w 5).toInt := by
    rw [n56, n46]; exact wide_mul _ _
  have fv1 := wide_step (hi := w 61) (lo := w 50) (c := w 52) fu1.1 p46
    (by rw [n50]; try ac_rfl) (.inr n52) (by rw [n61, n60]; try ac_rfl) fu1.2
    (mul_bounds m9 b5) (by norm_num)
  have flow1 := wide128_low (w 61) (w 50)
  rw [fv1.1] at flow1
  have fr1 : (w 51).toInt = (w 50).toNat % 2 ^ 62 := by
    rw [n51]; exact (toInt_low62 (w 50)).1
  have fs2 := wide_top (a := w 53) (b := w 62) (lo := w 64) (hi := w 63) fv1.1 n53 n62
    (.inr n64) n63 fv1.2
  have p70 : wide128 (w 74) (w 70) = (w 8).toInt * (w 2).toInt := by
    rw [n74, n70]; exact wide_mul _ _
  have fu2 := wide_step (hi := w 79) (lo := w 71) (c := w 73) fs2.1 p70
    (by rw [n71]; try ac_rfl) (.inl n73) (by rw [n79, n77]; try ac_rfl) fs2.2
    (mul_bounds m8 b2) (by norm_num)
  have p80 : wide128 (w 90) (w 80) = (w 9).toInt * (w 6).toInt := by
    rw [n90, n80]; exact wide_mul _ _
  have fv2 := wide_step (hi := w 95) (lo := w 84) (c := w 86) fu2.1 p80
    (by rw [n84]; try ac_rfl) (.inr n86) (by rw [n95, n94]; try ac_rfl) fu2.2
    (mul_bounds m9 b6) (by norm_num)
  have flow2 := wide128_low (w 95) (w 84)
  rw [fv2.1] at flow2
  have fr2 : (w 85).toInt = (w 84).toNat % 2 ^ 62 := by
    rw [n85]; exact (toInt_low62 (w 84)).1
  have fs3 := wide_top (a := w 87) (b := w 96) (lo := w 98) (hi := w 97) fv2.1 n87 n96
    (.inr n98) n97 fv2.2
  have p104 : wide128 (w 108) (w 104) = (w 8).toInt * (w 3).toInt := by
    rw [n108, n104]; exact wide_mul _ _
  have fu3 := wide_step (hi := w 113) (lo := w 105) (c := w 107) fs3.1 p104
    (by rw [n105]; try ac_rfl) (.inl n107) (by rw [n113, n111]; try ac_rfl) fs3.2
    (mul_bounds m8 b3) (by norm_num)
  have p114 : wide128 (w 124) (w 114) = (w 9).toInt * (w 7).toInt := by
    rw [n124, n114]; exact wide_mul _ _
  have fv3 := wide_step (hi := w 129) (lo := w 118) (c := w 120) fu3.1 p114
    (by rw [n118]; try ac_rfl) (.inr n120) (by rw [n129, n128]; try ac_rfl) fu3.2
    (mul_bounds m9 b7) (by norm_num)
  have flow3 := wide128_low (w 129) (w 118)
  rw [fv3.1] at flow3
  have fr3 : (w 119).toInt = (w 118).toNat % 2 ^ 62 := by
    rw [n119]; exact (toInt_low62 (w 118)).1
  have frow := row_bounds (f := (w 3).toInt) (g := (w 7).toInt) sum8
    (abs_le.mpr b3) (abs_le.mpr b7)
  have fsize := (fun (c : Int) (h : -(2 ^ 70) ≤ c ∧ c ≤ 2 ^ 70) =>
    (⟨by have := frow.1; omega, by have := frow.2; omega⟩ :
      -(2 ^ 124 + 2 ^ 70) ≤ c + (w 8).toInt * (w 3).toInt + (w 9).toInt * (w 7).toInt ∧
        c + (w 8).toInt * (w 3).toInt + (w 9).toInt * (w 7).toInt ≤ 2 ^ 124 + 2 ^ 70)) _
    ⟨le_trans (by norm_num) fs3.2.1, le_trans fs3.2.2 (by norm_num)⟩
  have ftop := shifted_low (a := w 121) (b := w 130) (lo := w 132) fv3.1 n121 n130 (.inr n132)
    fsize
  have p18 : wide128 (w 29) (w 18) = (w 10).toInt * (w 0).toInt := by
    rw [n29, n18]; exact wide_mul _ _
  have p14 : wide128 (w 24) (w 14) = (w 11).toInt * (w 4).toInt := by
    rw [n24, n14]; exact wide_mul _ _
  have g0 := wide_step (hi := w 31) (lo := w 20) (c := w 21) p18 p14
    (by rw [n20]; try ac_rfl) (.inl n21) (by rw [n31, n30]; try ac_rfl) (mul_bounds m10 b0)
    (mul_bounds m11 b4) (by norm_num)
  have gs1 := wide_top (a := w 22) (b := w 32) (lo := w 33) (hi := w 35) g0.1 n22 n32
    (.inl n33) n35 g0.2
  have p38 : wide128 (w 44) (w 38) = (w 10).toInt * (w 1).toInt := by
    rw [n44, n38]; exact wide_mul _ _
  have gu1 := wide_step (hi := w 48) (lo := w 41) (c := w 42) gs1.1 p38
    (by rw [n41]; try ac_rfl) (.inl n42) (by rw [n48, n47]; try ac_rfl) gs1.2
    (mul_bounds m10 b1) (by norm_num)
  have p49 : wide128 (w 59) (w 49) = (w 11).toInt * (w 5).toInt := by
    rw [n59, n49]; exact wide_mul _ _
  have gv1 := wide_step (hi := w 66) (lo := w 54) (c := w 57) gu1.1 p49
    (by rw [n54]; try ac_rfl) (.inr n57) (by rw [n66, n65]; try ac_rfl) gu1.2
    (mul_bounds m11 b5) (by norm_num)
  have glow1 := wide128_low (w 66) (w 54)
  rw [gv1.1] at glow1
  have gr1 : (w 55).toInt = (w 54).toNat % 2 ^ 62 := by
    rw [n55]; exact (toInt_low62 (w 54)).1
  have gs2 := wide_top (a := w 58) (b := w 67) (lo := w 68) (hi := w 69) gv1.1 n58 n67
    (.inl n68) n69 gv1.2
  have p72 : wide128 (w 78) (w 72) = (w 10).toInt * (w 2).toInt := by
    rw [n78, n72]; exact wide_mul _ _
  have gu2 := wide_step (hi := w 82) (lo := w 75) (c := w 76) gs2.1 p72
    (by rw [n75]; try ac_rfl) (.inl n76) (by rw [n82, n81]; try ac_rfl) gs2.2
    (mul_bounds m10 b2) (by norm_num)
  have p83 : wide128 (w 93) (w 83) = (w 11).toInt * (w 6).toInt := by
    rw [n93, n83]; exact wide_mul _ _
  have gv2 := wide_step (hi := w 100) (lo := w 88) (c := w 91) gu2.1 p83
    (by rw [n88]; try ac_rfl) (.inr n91) (by rw [n100, n99]; try ac_rfl) gu2.2
    (mul_bounds m11 b6) (by norm_num)
  have glow2 := wide128_low (w 100) (w 88)
  rw [gv2.1] at glow2
  have gr2 : (w 89).toInt = (w 88).toNat % 2 ^ 62 := by
    rw [n89]; exact (toInt_low62 (w 88)).1
  have gs3 := wide_top (a := w 92) (b := w 101) (lo := w 102) (hi := w 103) gv2.1 n92 n101
    (.inl n102) n103 gv2.2
  have p106 : wide128 (w 112) (w 106) = (w 10).toInt * (w 3).toInt := by
    rw [n112, n106]; exact wide_mul _ _
  have gu3 := wide_step (hi := w 116) (lo := w 109) (c := w 110) gs3.1 p106
    (by rw [n109]; try ac_rfl) (.inl n110) (by rw [n116, n115]; try ac_rfl) gs3.2
    (mul_bounds m10 b3) (by norm_num)
  have p117 : wide128 (w 127) (w 117) = (w 11).toInt * (w 7).toInt := by
    rw [n127, n117]; exact wide_mul _ _
  have gv3 := wide_step (hi := w 134) (lo := w 122) (c := w 125) gu3.1 p117
    (by rw [n122]; try ac_rfl) (.inr n125) (by rw [n134, n133]; try ac_rfl) gu3.2
    (mul_bounds m11 b7) (by norm_num)
  have glow3 := wide128_low (w 134) (w 122)
  rw [gv3.1] at glow3
  have gr3 : (w 123).toInt = (w 122).toNat % 2 ^ 62 := by
    rw [n123]; exact (toInt_low62 (w 122)).1
  have grow := row_bounds (f := (w 3).toInt) (g := (w 7).toInt) sum10
    (abs_le.mpr b3) (abs_le.mpr b7)
  have gsize := (fun (c : Int) (h : -(2 ^ 70) ≤ c ∧ c ≤ 2 ^ 70) =>
    (⟨by have := grow.1; omega, by have := grow.2; omega⟩ :
      -(2 ^ 124 + 2 ^ 70) ≤ c + (w 10).toInt * (w 3).toInt + (w 11).toInt * (w 7).toInt ∧
        c + (w 10).toInt * (w 3).toInt + (w 11).toInt * (w 7).toInt ≤ 2 ^ 124 + 2 ^ 70)) _
    ⟨le_trans (by norm_num) gs3.2.1, le_trans gs3.2.2 (by norm_num)⟩
  have gtop := shifted_low (a := w 126) (b := w 135) (lo := w 136) gv3.1 n126 n135 (.inl n136)
    gsize
  have results : updateFg4.extract.outs =
      [.node 51, .node 85, .node 119, .node 132, .node 55, .node 89, .node 123, .node 136] := by
    decide +kernel
  have o0 : updateFg4.extract.eval F args 0 = w 51 :=
    trace.out (a := .node 51) (by rw [results]; rfl)
  have o1 : updateFg4.extract.eval F args 1 = w 85 :=
    trace.out (a := .node 85) (by rw [results]; rfl)
  have o2 : updateFg4.extract.eval F args 2 = w 119 :=
    trace.out (a := .node 119) (by rw [results]; rfl)
  have o3 : updateFg4.extract.eval F args 3 = w 132 :=
    trace.out (a := .node 132) (by rw [results]; rfl)
  have o4 : updateFg4.extract.eval F args 4 = w 55 :=
    trace.out (a := .node 55) (by rw [results]; rfl)
  have o5 : updateFg4.extract.eval F args 5 = w 89 :=
    trace.out (a := .node 89) (by rw [results]; rfl)
  have o6 : updateFg4.extract.eval F args 6 = w 123 :=
    trace.out (a := .node 123) (by rw [results]; rfl)
  have o7 : updateFg4.extract.eval F args 7 = w 136 :=
    trace.out (a := .node 136) (by rw [results]; rfl)
  refine ⟨?_, ?_, fun j lt => ?_, ?_, ?_⟩
  · simp only [limbsAt, Nat.reduceAdd, o0, o1, o2, o3, argument 0 (by decide), argument 1 (by
    decide), argument 2 (by decide), argument 3 (by decide), argument 4 (by decide), argument 5 (by
    decide), argument 6 (by decide), argument 7 (by decide), argument 8 (by decide), argument 9 (by
    decide), ftop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero1)).symm
    have e1 := limb_split flow1 fr1
    have e2 := limb_split flow2 fr2
    have e3 := limb_split flow3 fr3
    linear_combination (-1 : Int) * e0 - 2 ^ 62 * e1 - 2 ^ 124 * e2 - 2 ^ 186 * e3
  · simp only [limbsAt, Nat.reduceAdd, o4, o5, o6, o7, argument 0 (by decide), argument 1 (by
    decide), argument 2 (by decide), argument 3 (by decide), argument 4 (by decide), argument 5 (by
    decide), argument 6 (by decide), argument 7 (by decide), argument 10 (by decide), argument 11
    (by decide), gtop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero2)).symm
    have e1 := limb_split glow1 gr1
    have e2 := limb_split glow2 gr2
    have e3 := limb_split glow3 gr3
    linear_combination (-1 : Int) * e0 - 2 ^ 62 * e1 - 2 ^ 124 * e2 - 2 ^ 186 * e3
  · have range (x : Word) : 0 ≤ ((x.toNat % 2 ^ 62 : Nat) : Int) ∧
        ((x.toNat % 2 ^ 62 : Nat) : Int) < 2 ^ 62 := by omega
    match j, lt with
    | 0, _ => simp only [Nat.reduceAdd, o0, o4, fr1, gr1]; omega
    | 1, _ => simp only [Nat.reduceAdd, o1, o5, fr2, gr2]; omega
    | 2, _ => simp only [Nat.reduceAdd, o2, o6, fr3, gr3]; omega
    | j + 3, lt => exact absurd lt (by omega)
  · change |(updateFg4.extract.eval F args 3).toInt| ≤ _
    rw [o3, ftop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) fsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) fsize.2) (by norm_num)⟩
  · change |(updateFg4.extract.eval F args 7).toInt| ≤ _
    rw [o7, gtop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) gsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) gsize.2) (by norm_num)⟩

set_option maxRecDepth 100000 in
/-- The update of `f` and `g` with 5 limbs. -/
theorem updateFg5_updates (F : Calls) (args : List Word) (length : args.length = 14)
    (input : FgInput 5 fun i => (args.getD i 0).toInt) :
    FgResult 5 (fun i => (args.getD i 0).toInt)
      (fun j => (updateFg5.extract.eval F args j).toInt) := by
  have trace : Trace F updateFg5.extract 173 args (wordOf F args updateFg5.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args updateFg5.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 14) : (args.getD i 0).toInt = (w i).toInt := by
    rw [trace.arg i (length ▸ lt)]
  obtain ⟨limbs, first, second, zero1, zero2⟩ := input
  have small (i : Nat) (lt : i < 10) : -(2 ^ 62) ≤ (w i).toInt ∧ (w i).toInt ≤ 2 ^ 62 := by
    rw [← argument i (by omega)]; exact abs_le.mp (limbs i lt)
  have b0 := small 0 (by decide)
  have b1 := small 1 (by decide)
  have b2 := small 2 (by decide)
  have b3 := small 3 (by decide)
  have b4 := small 4 (by decide)
  have b5 := small 5 (by decide)
  have b6 := small 6 (by decide)
  have b7 := small 7 (by decide)
  have b8 := small 8 (by decide)
  have b9 := small 9 (by decide)
  have sum10 : |(w 10).toInt| + |(w 11).toInt| ≤ 2 ^ 62 := by
    rw [← argument 10 (by decide), ← argument 11 (by decide)]; exact first
  have m10 : -(2 ^ 62) ≤ (w 10).toInt ∧ (w 10).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum10)
  have m11 : -(2 ^ 62) ≤ (w 11).toInt ∧ (w 11).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum10)
  replace zero1 : ((w 10).toInt * (w 0).toInt + (w 11).toInt * (w 5).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 10 (by decide), ← argument 11 (by decide), ← argument 0 (by decide),
      ← argument 5 (by decide)]
    exact zero1
  have sum12 : |(w 12).toInt| + |(w 13).toInt| ≤ 2 ^ 62 := by
    rw [← argument 12 (by decide), ← argument 13 (by decide)]; exact second
  have m12 : -(2 ^ 62) ≤ (w 12).toInt ∧ (w 12).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) sum12)
  have m13 : -(2 ^ 62) ≤ (w 13).toInt ∧ (w 13).toInt ≤ 2 ^ 62 :=
    abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) sum12)
  replace zero2 : ((w 12).toInt * (w 0).toInt + (w 13).toInt * (w 5).toInt) % 2 ^ 62 = 0 := by
    rw [← argument 12 (by decide), ← argument 13 (by decide), ← argument 0 (by decide),
      ← argument 5 (by decide)]
    exact zero2
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [53, 87, 121, 155, 168, 57, 91,
    125, 159, 172]
  have p14 : wide128 (w 25) (w 14) = (w 10).toInt * (w 0).toInt := by
    rw [n25, n14]; exact wide_mul _ _
  have p15 : wide128 (w 21) (w 15) = (w 11).toInt * (w 5).toInt := by
    rw [n21, n15]; exact wide_mul _ _
  have f0 := wide_step (hi := w 28) (lo := w 17) (c := w 18) p14 p15
    (by rw [n17]; try ac_rfl) (.inl n18) (by rw [n28, n27]; try ac_rfl) (mul_bounds m10 b0)
    (mul_bounds m11 b5) (by norm_num)
  have fs1 := wide_top (a := w 19) (b := w 29) (lo := w 30) (hi := w 36) f0.1 n19 n29
    (.inr n30) n36 f0.2
  have p38 : wide128 (w 42) (w 38) = (w 10).toInt * (w 1).toInt := by
    rw [n42, n38]; exact wide_mul _ _
  have fu1 := wide_step (hi := w 47) (lo := w 39) (c := w 41) fs1.1 p38
    (by rw [n39]; try ac_rfl) (.inl n41) (by rw [n47, n45]; try ac_rfl) fs1.2
    (mul_bounds m10 b1) (by norm_num)
  have p48 : wide128 (w 58) (w 48) = (w 11).toInt * (w 6).toInt := by
    rw [n58, n48]; exact wide_mul _ _
  have fv1 := wide_step (hi := w 63) (lo := w 52) (c := w 54) fu1.1 p48
    (by rw [n52]; try ac_rfl) (.inr n54) (by rw [n63, n62]; try ac_rfl) fu1.2
    (mul_bounds m11 b6) (by norm_num)
  have flow1 := wide128_low (w 63) (w 52)
  rw [fv1.1] at flow1
  have fr1 : (w 53).toInt = (w 52).toNat % 2 ^ 62 := by
    rw [n53]; exact (toInt_low62 (w 52)).1
  have fs2 := wide_top (a := w 55) (b := w 64) (lo := w 66) (hi := w 65) fv1.1 n55 n64
    (.inr n66) n65 fv1.2
  have p72 : wide128 (w 76) (w 72) = (w 10).toInt * (w 2).toInt := by
    rw [n76, n72]; exact wide_mul _ _
  have fu2 := wide_step (hi := w 81) (lo := w 73) (c := w 75) fs2.1 p72
    (by rw [n73]; try ac_rfl) (.inl n75) (by rw [n81, n79]; try ac_rfl) fs2.2
    (mul_bounds m10 b2) (by norm_num)
  have p82 : wide128 (w 92) (w 82) = (w 11).toInt * (w 7).toInt := by
    rw [n92, n82]; exact wide_mul _ _
  have fv2 := wide_step (hi := w 97) (lo := w 86) (c := w 88) fu2.1 p82
    (by rw [n86]; try ac_rfl) (.inr n88) (by rw [n97, n96]; try ac_rfl) fu2.2
    (mul_bounds m11 b7) (by norm_num)
  have flow2 := wide128_low (w 97) (w 86)
  rw [fv2.1] at flow2
  have fr2 : (w 87).toInt = (w 86).toNat % 2 ^ 62 := by
    rw [n87]; exact (toInt_low62 (w 86)).1
  have fs3 := wide_top (a := w 89) (b := w 98) (lo := w 100) (hi := w 99) fv2.1 n89 n98
    (.inr n100) n99 fv2.2
  have p106 : wide128 (w 110) (w 106) = (w 10).toInt * (w 3).toInt := by
    rw [n110, n106]; exact wide_mul _ _
  have fu3 := wide_step (hi := w 115) (lo := w 107) (c := w 109) fs3.1 p106
    (by rw [n107]; try ac_rfl) (.inl n109) (by rw [n115, n113]; try ac_rfl) fs3.2
    (mul_bounds m10 b3) (by norm_num)
  have p116 : wide128 (w 126) (w 116) = (w 11).toInt * (w 8).toInt := by
    rw [n126, n116]; exact wide_mul _ _
  have fv3 := wide_step (hi := w 131) (lo := w 120) (c := w 122) fu3.1 p116
    (by rw [n120]; try ac_rfl) (.inr n122) (by rw [n131, n130]; try ac_rfl) fu3.2
    (mul_bounds m11 b8) (by norm_num)
  have flow3 := wide128_low (w 131) (w 120)
  rw [fv3.1] at flow3
  have fr3 : (w 121).toInt = (w 120).toNat % 2 ^ 62 := by
    rw [n121]; exact (toInt_low62 (w 120)).1
  have fs4 := wide_top (a := w 123) (b := w 132) (lo := w 134) (hi := w 133) fv3.1 n123 n132
    (.inr n134) n133 fv3.2
  have p140 : wide128 (w 144) (w 140) = (w 10).toInt * (w 4).toInt := by
    rw [n144, n140]; exact wide_mul _ _
  have fu4 := wide_step (hi := w 149) (lo := w 141) (c := w 143) fs4.1 p140
    (by rw [n141]; try ac_rfl) (.inl n143) (by rw [n149, n147]; try ac_rfl) fs4.2
    (mul_bounds m10 b4) (by norm_num)
  have p150 : wide128 (w 160) (w 150) = (w 11).toInt * (w 9).toInt := by
    rw [n160, n150]; exact wide_mul _ _
  have fv4 := wide_step (hi := w 165) (lo := w 154) (c := w 156) fu4.1 p150
    (by rw [n154]; try ac_rfl) (.inr n156) (by rw [n165, n164]; try ac_rfl) fu4.2
    (mul_bounds m11 b9) (by norm_num)
  have flow4 := wide128_low (w 165) (w 154)
  rw [fv4.1] at flow4
  have fr4 : (w 155).toInt = (w 154).toNat % 2 ^ 62 := by
    rw [n155]; exact (toInt_low62 (w 154)).1
  have frow := row_bounds (f := (w 4).toInt) (g := (w 9).toInt) sum10
    (abs_le.mpr b4) (abs_le.mpr b9)
  have fsize := (fun (c : Int) (h : -(2 ^ 70) ≤ c ∧ c ≤ 2 ^ 70) =>
    (⟨by have := frow.1; omega, by have := frow.2; omega⟩ :
      -(2 ^ 124 + 2 ^ 70) ≤ c + (w 10).toInt * (w 4).toInt + (w 11).toInt * (w 9).toInt ∧
        c + (w 10).toInt * (w 4).toInt + (w 11).toInt * (w 9).toInt ≤ 2 ^ 124 + 2 ^ 70)) _
    ⟨le_trans (by norm_num) fs4.2.1, le_trans fs4.2.2 (by norm_num)⟩
  have ftop := shifted_low (a := w 157) (b := w 166) (lo := w 168) fv4.1 n157 n166 (.inr n168)
    fsize
  have p20 : wide128 (w 31) (w 20) = (w 12).toInt * (w 0).toInt := by
    rw [n31, n20]; exact wide_mul _ _
  have p16 : wide128 (w 26) (w 16) = (w 13).toInt * (w 5).toInt := by
    rw [n26, n16]; exact wide_mul _ _
  have g0 := wide_step (hi := w 33) (lo := w 22) (c := w 23) p20 p16
    (by rw [n22]; try ac_rfl) (.inl n23) (by rw [n33, n32]; try ac_rfl) (mul_bounds m12 b0)
    (mul_bounds m13 b5) (by norm_num)
  have gs1 := wide_top (a := w 24) (b := w 34) (lo := w 35) (hi := w 37) g0.1 n24 n34
    (.inl n35) n37 g0.2
  have p40 : wide128 (w 46) (w 40) = (w 12).toInt * (w 1).toInt := by
    rw [n46, n40]; exact wide_mul _ _
  have gu1 := wide_step (hi := w 50) (lo := w 43) (c := w 44) gs1.1 p40
    (by rw [n43]; try ac_rfl) (.inl n44) (by rw [n50, n49]; try ac_rfl) gs1.2
    (mul_bounds m12 b1) (by norm_num)
  have p51 : wide128 (w 61) (w 51) = (w 13).toInt * (w 6).toInt := by
    rw [n61, n51]; exact wide_mul _ _
  have gv1 := wide_step (hi := w 68) (lo := w 56) (c := w 59) gu1.1 p51
    (by rw [n56]; try ac_rfl) (.inr n59) (by rw [n68, n67]; try ac_rfl) gu1.2
    (mul_bounds m13 b6) (by norm_num)
  have glow1 := wide128_low (w 68) (w 56)
  rw [gv1.1] at glow1
  have gr1 : (w 57).toInt = (w 56).toNat % 2 ^ 62 := by
    rw [n57]; exact (toInt_low62 (w 56)).1
  have gs2 := wide_top (a := w 60) (b := w 69) (lo := w 70) (hi := w 71) gv1.1 n60 n69
    (.inl n70) n71 gv1.2
  have p74 : wide128 (w 80) (w 74) = (w 12).toInt * (w 2).toInt := by
    rw [n80, n74]; exact wide_mul _ _
  have gu2 := wide_step (hi := w 84) (lo := w 77) (c := w 78) gs2.1 p74
    (by rw [n77]; try ac_rfl) (.inl n78) (by rw [n84, n83]; try ac_rfl) gs2.2
    (mul_bounds m12 b2) (by norm_num)
  have p85 : wide128 (w 95) (w 85) = (w 13).toInt * (w 7).toInt := by
    rw [n95, n85]; exact wide_mul _ _
  have gv2 := wide_step (hi := w 102) (lo := w 90) (c := w 93) gu2.1 p85
    (by rw [n90]; try ac_rfl) (.inr n93) (by rw [n102, n101]; try ac_rfl) gu2.2
    (mul_bounds m13 b7) (by norm_num)
  have glow2 := wide128_low (w 102) (w 90)
  rw [gv2.1] at glow2
  have gr2 : (w 91).toInt = (w 90).toNat % 2 ^ 62 := by
    rw [n91]; exact (toInt_low62 (w 90)).1
  have gs3 := wide_top (a := w 94) (b := w 103) (lo := w 104) (hi := w 105) gv2.1 n94 n103
    (.inl n104) n105 gv2.2
  have p108 : wide128 (w 114) (w 108) = (w 12).toInt * (w 3).toInt := by
    rw [n114, n108]; exact wide_mul _ _
  have gu3 := wide_step (hi := w 118) (lo := w 111) (c := w 112) gs3.1 p108
    (by rw [n111]; try ac_rfl) (.inl n112) (by rw [n118, n117]; try ac_rfl) gs3.2
    (mul_bounds m12 b3) (by norm_num)
  have p119 : wide128 (w 129) (w 119) = (w 13).toInt * (w 8).toInt := by
    rw [n129, n119]; exact wide_mul _ _
  have gv3 := wide_step (hi := w 136) (lo := w 124) (c := w 127) gu3.1 p119
    (by rw [n124]; try ac_rfl) (.inr n127) (by rw [n136, n135]; try ac_rfl) gu3.2
    (mul_bounds m13 b8) (by norm_num)
  have glow3 := wide128_low (w 136) (w 124)
  rw [gv3.1] at glow3
  have gr3 : (w 125).toInt = (w 124).toNat % 2 ^ 62 := by
    rw [n125]; exact (toInt_low62 (w 124)).1
  have gs4 := wide_top (a := w 128) (b := w 137) (lo := w 138) (hi := w 139) gv3.1 n128 n137
    (.inl n138) n139 gv3.2
  have p142 : wide128 (w 148) (w 142) = (w 12).toInt * (w 4).toInt := by
    rw [n148, n142]; exact wide_mul _ _
  have gu4 := wide_step (hi := w 152) (lo := w 145) (c := w 146) gs4.1 p142
    (by rw [n145]; try ac_rfl) (.inl n146) (by rw [n152, n151]; try ac_rfl) gs4.2
    (mul_bounds m12 b4) (by norm_num)
  have p153 : wide128 (w 163) (w 153) = (w 13).toInt * (w 9).toInt := by
    rw [n163, n153]; exact wide_mul _ _
  have gv4 := wide_step (hi := w 170) (lo := w 158) (c := w 161) gu4.1 p153
    (by rw [n158]; try ac_rfl) (.inr n161) (by rw [n170, n169]; try ac_rfl) gu4.2
    (mul_bounds m13 b9) (by norm_num)
  have glow4 := wide128_low (w 170) (w 158)
  rw [gv4.1] at glow4
  have gr4 : (w 159).toInt = (w 158).toNat % 2 ^ 62 := by
    rw [n159]; exact (toInt_low62 (w 158)).1
  have grow := row_bounds (f := (w 4).toInt) (g := (w 9).toInt) sum12
    (abs_le.mpr b4) (abs_le.mpr b9)
  have gsize := (fun (c : Int) (h : -(2 ^ 70) ≤ c ∧ c ≤ 2 ^ 70) =>
    (⟨by have := grow.1; omega, by have := grow.2; omega⟩ :
      -(2 ^ 124 + 2 ^ 70) ≤ c + (w 12).toInt * (w 4).toInt + (w 13).toInt * (w 9).toInt ∧
        c + (w 12).toInt * (w 4).toInt + (w 13).toInt * (w 9).toInt ≤ 2 ^ 124 + 2 ^ 70)) _
    ⟨le_trans (by norm_num) gs4.2.1, le_trans gs4.2.2 (by norm_num)⟩
  have gtop := shifted_low (a := w 162) (b := w 171) (lo := w 172) gv4.1 n162 n171 (.inl n172)
    gsize
  have results : updateFg5.extract.outs =
      [.node 53, .node 87, .node 121, .node 155, .node 168, .node 57, .node 91, .node 125, .node
        159, .node 172] := by
    decide +kernel
  have o0 : updateFg5.extract.eval F args 0 = w 53 :=
    trace.out (a := .node 53) (by rw [results]; rfl)
  have o1 : updateFg5.extract.eval F args 1 = w 87 :=
    trace.out (a := .node 87) (by rw [results]; rfl)
  have o2 : updateFg5.extract.eval F args 2 = w 121 :=
    trace.out (a := .node 121) (by rw [results]; rfl)
  have o3 : updateFg5.extract.eval F args 3 = w 155 :=
    trace.out (a := .node 155) (by rw [results]; rfl)
  have o4 : updateFg5.extract.eval F args 4 = w 168 :=
    trace.out (a := .node 168) (by rw [results]; rfl)
  have o5 : updateFg5.extract.eval F args 5 = w 57 :=
    trace.out (a := .node 57) (by rw [results]; rfl)
  have o6 : updateFg5.extract.eval F args 6 = w 91 :=
    trace.out (a := .node 91) (by rw [results]; rfl)
  have o7 : updateFg5.extract.eval F args 7 = w 125 :=
    trace.out (a := .node 125) (by rw [results]; rfl)
  have o8 : updateFg5.extract.eval F args 8 = w 159 :=
    trace.out (a := .node 159) (by rw [results]; rfl)
  have o9 : updateFg5.extract.eval F args 9 = w 172 :=
    trace.out (a := .node 172) (by rw [results]; rfl)
  refine ⟨?_, ?_, fun j lt => ?_, ?_, ?_⟩
  · simp only [limbsAt, Nat.reduceAdd, o0, o1, o2, o3, o4, argument 0 (by decide), argument 1 (by
    decide), argument 2 (by decide), argument 3 (by decide), argument 4 (by decide), argument 5 (by
    decide), argument 6 (by decide), argument 7 (by decide), argument 8 (by decide), argument 9 (by
    decide), argument 10 (by decide), argument 11 (by decide), ftop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero1)).symm
    have e1 := limb_split flow1 fr1
    have e2 := limb_split flow2 fr2
    have e3 := limb_split flow3 fr3
    have e4 := limb_split flow4 fr4
    linear_combination (-1 : Int) * e0 - 2 ^ 62 * e1 - 2 ^ 124 * e2 - 2 ^ 186 * e3 - 2 ^ 248 * e4
  · simp only [limbsAt, Nat.reduceAdd, o5, o6, o7, o8, o9, argument 0 (by decide), argument 1 (by
    decide), argument 2 (by decide), argument 3 (by decide), argument 4 (by decide), argument 5 (by
    decide), argument 6 (by decide), argument 7 (by decide), argument 8 (by decide), argument 9 (by
    decide), argument 12 (by decide), argument 13 (by decide), gtop]
    have e0 := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero zero2)).symm
    have e1 := limb_split glow1 gr1
    have e2 := limb_split glow2 gr2
    have e3 := limb_split glow3 gr3
    have e4 := limb_split glow4 gr4
    linear_combination (-1 : Int) * e0 - 2 ^ 62 * e1 - 2 ^ 124 * e2 - 2 ^ 186 * e3 - 2 ^ 248 * e4
  · have range (x : Word) : 0 ≤ ((x.toNat % 2 ^ 62 : Nat) : Int) ∧
        ((x.toNat % 2 ^ 62 : Nat) : Int) < 2 ^ 62 := by omega
    match j, lt with
    | 0, _ => simp only [Nat.reduceAdd, o0, o5, fr1, gr1]; omega
    | 1, _ => simp only [Nat.reduceAdd, o1, o6, fr2, gr2]; omega
    | 2, _ => simp only [Nat.reduceAdd, o2, o7, fr3, gr3]; omega
    | 3, _ => simp only [Nat.reduceAdd, o3, o8, fr4, gr4]; omega
    | j + 4, lt => exact absurd lt (by omega)
  · change |(updateFg5.extract.eval F args 4).toInt| ≤ _
    rw [o4, ftop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) fsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) fsize.2) (by norm_num)⟩
  · change |(updateFg5.extract.eval F args 9).toInt| ≤ _
    rw [o9, gtop]
    exact abs_le.mpr ⟨le_trans (by norm_num) (Int.ediv_le_ediv (by norm_num) gsize.1),
      le_trans (Int.ediv_le_ediv (by norm_num) gsize.2) (by norm_num)⟩

end BtcLean.Impl.ISA.RV64.CoreSecp
