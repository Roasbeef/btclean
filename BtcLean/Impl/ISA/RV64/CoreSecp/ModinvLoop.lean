import BtcLean.Impl.ISA.RV64.CoreSecp.ModinvFg
import BtcLean.Impl.ISA.Secp.Batch
import BtcLean.Impl.ISA.Secp.LowBits

/-!
  # The inner loop of the modular inverse of Bitcoin Core

  `secp256k1_modinv64_var` does 62 divsteps at once on the low 64 bits of `f` and `g`. Each turn of
  its inner loop, from `0x6a9c0a` to `0x6a9c7c`, adds a multiple of `f` to `g` and removes the
  zeros. The count of the zeros comes from `__ctzdi2` of libgcc.

  Checked claims:
  * `divsteps_step`: one turn keeps the matrix of the divsteps done so far and reduces the number
    of those that are left.

  The count of zeros is an assumption, `CountsZeros`, as for the other functions of the C library.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.ISA.Secp.Divsteps
open BtcLean.Impl.Btcd.RiscV (Word)

/-- `__ctzdi2`, through its stub at `0x61000`. It is a leaf function, so it also keeps the return
address register. -/
def ctzCall : Callee :=
  { entry := 0x61000, number := 65, objects := [], scalars := [10], sp := 2, frame := 0,
    result := some 10, kept := 1 :: saved }

/-- What `__ctzdi2` gives: for a nonzero argument, the number of its zero bits at the low end. -/
def CountsZeros (F : Calls) : Prop :=
  ∀ x : Word, x ≠ 0 → ∃ z : Nat, z < 64 ∧ F ctzCall.number [x] 0 = BitVec.ofNat 64 z ∧
    2 ^ z ∣ x.toNat ∧ x.toNat / 2 ^ z % 2 = 1

/-- One turn of the inner loop. The arguments are the registers that the loop changes: the zeros of
the last turn, `f`, `v`, the steps left, the last counter, `r`, `q`, `u`, `g` and the counter. -/
def divsteps : Function where
  entry := 0x6a9c0a
  number := 64
  objects := []
  scalars := [15, 19, 22, 23, 24, 25, 26, 27, 28, 29]
  fixed := [(8, 0xffffffffffffffff), (9, 64), (21, 1)]
  sp := 2
  frame := 0
  result := none
  kept := [2, 3, 4, 8, 9, 18, 21]
  code := modinv64VarCode
  pools := []
  callees := [ctzCall]
  joins := [(0x6a9c0a, 0x6a9c40), (0x6a9c14, 0x6a9c1c), (0x6a9d4e, 0x6a9d56)]

read_segment divsteps 4000 0x6a9c7c [15, 19, 22, 23, 24, 25, 26, 27, 28, 29, 1]

/-- The registers of the loop, in the order of `divsteps.scalars`, in a batch that began at `s0`.
The state after the divsteps done so far is `s`, `i` steps are left, and the matrix is `u`, `v`,
`q`, `r`. -/
structure Held (s0 s : State) (i : Nat) (u v q r : Int) (a : Nat → Word) : Prop where
  /-- The matrix takes the numbers of `s0` to those of `s`. -/
  batch : Batch s0 s i u v q r
  /-- The number `f` is odd. -/
  f_odd : s.f % 2 = 1
  /-- While steps are left, `g` is odd. -/
  g_odd : 0 < i → s.g % 2 = 1
  /-- The register of the steps that are left. -/
  steps : (a 3).toInt = i
  /-- The first element of the matrix. -/
  u : (a 7).toInt = u
  /-- The second element of the matrix. -/
  v : (a 2).toInt = v
  /-- The third element of the matrix. -/
  q : (a 6).toInt = q
  /-- The fourth element of the matrix. -/
  r : (a 5).toInt = r
  /-- The counter. -/
  eta : (a 9).toInt = s.eta
  /-- The counter is the difference of the last counter and the last zeros. -/
  parts : a 9 = a 4 - a 0
  /-- The low bits of `f`. -/
  flow : Low (i + 2) (a 1) s.f
  /-- The low bits of `g`. -/
  glow : Low (i + 2) (a 8) s.g

/-- While steps are left, the counter is bounded. -/
theorem Held.counter {s0 s : State} {i : Nat} {u v q r : Int} {a : Nat → Word}
    (h : Held s0 s i u v q r a) (within : Within (2 ^ 256) s0) (kept : Kept 256 s0)
    (more : 0 < i) : -257 ≤ s.eta ∧ s.eta ≤ 257 := by
  obtain ⟨e, chain, same⟩ := h.batch.run
  have nonzero : s.g ≠ 0 := by
    have := h.g_odd more
    omega
  rw [same nonzero] at chain
  have out := (chain.within within le_rfl kept).2
  have one := out.1
  have two := out.2.1
  dsimp only at one two
  omega

set_option maxRecDepth 100000 in
/-- One turn of the inner loop. -/
theorem divsteps_step (F : Calls) (zeros : CountsZeros F) (args : List Word)
    (length : args.length = 10) {s0 s : State} {i : Nat} {u v q r : Int}
    (within : Within (2 ^ 256) s0) (kept : Kept 256 s0)
    (h : Held s0 s i u v q r fun k => args.getD k 0) (more : 0 < i) :
    ∃ (t : State) (j : Nat) (u' v' q' r' : Int), j < i ∧
      Held s0 t j u' v' q' r' (divsteps.extract.eval F args) := by
  have trace : Trace F divsteps.extract 91 args (wordOf F args divsteps.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args divsteps.extract.ops = w
  intro trace
  have argument (k : Nat) (lt : k < 10) : args.getD k 0 = w k := by
    rw [trace.arg k (length ▸ lt)]
  have counter := h.counter within kept more
  have le := h.batch.left
  have g_odd := h.g_odd more
  have i_word : w 3 = BitVec.ofNat 64 i := by
    rw [← argument 3 (by decide)]; exact eq_count h.steps
  have eta_value : (w 9).toInt = s.eta := by rw [← argument 9 (by decide)]; exact h.eta
  have u_value : (w 7).toInt = u := by rw [← argument 7 (by decide)]; exact h.u
  have v_value : (w 2).toInt = v := by rw [← argument 2 (by decide)]; exact h.v
  have q_value : (w 6).toInt = q := by rw [← argument 6 (by decide)]; exact h.q
  have r_value : (w 5).toInt = r := by rw [← argument 5 (by decide)]; exact h.r
  have parts : w 9 = w 4 - w 0 := by
    rw [← argument 9 (by decide), ← argument 4 (by decide), ← argument 0 (by decide)]
    exact h.parts
  have flow : Low (i + 2) (w 1) s.f := by rw [← argument 1 (by decide)]; exact h.flow
  have glow : Low (i + 2) (w 8) s.g := by rw [← argument 8 (by decide)]; exact h.glow
  have size : |u| + |v| ≤ 2 ^ 62 ∧ |q| + |r| ≤ 2 ^ 62 := by
    have grow : (2 : Int) ^ (62 - i) ≤ 2 ^ 62 := pow_le_pow_right₀ (by decide) (by omega)
    exact ⟨h.batch.first.trans grow, h.batch.second.trans grow⟩
  have one_u := le_trans (le_add_of_nonneg_right (abs_nonneg _)) size.1
  have one_v := le_trans (le_add_of_nonneg_left (abs_nonneg _)) size.1
  have i_value : (w 3).toInt = i := by rw [← argument 3 (by decide)]; exact h.steps
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [84, 66, 90, 87, 68, 81, 80, 89, 88, 91]
  -- The numbers after they change places, if they do.
  have turn_eta : 0 ≤ (turned s).eta ∧ (turned s).eta ≤ 257 := by
    unfold turned
    split
    · exact ⟨show 0 ≤ -s.eta by omega, show -s.eta ≤ 257 by omega⟩
    · exact ⟨by omega, counter.2⟩
  obtain ⟨L, L_def⟩ : ∃ L : Nat, L = min ((turned s).eta.toNat + 1) i := ⟨_, rfl⟩
  have L_one : 1 ≤ L := by omega
  have L_le : L ≤ i := by omega
  -- The words of the two ways.
  obtain ⟨c, H, u', v', q', r', c_size, matrix, new_u, new_v, new_q, new_r, new_eta, new_f, new_g,
      zero, multiple⟩ : ∃ (c : Nat) (H : Word) (u' v' q' r' : Int), (c = 4 ∨ c = 6) ∧
      (u', v', q', r') = (if s.eta < 0 then (q, r, -u, -v) else (u, v, q, r)) ∧
      (w 71).toInt = u' ∧ (w 67).toInt = v' ∧ (w 70).toInt = q' ∧ (w 69).toInt = r' ∧
      (w 68).toInt = (turned s).eta ∧ Low (i + 2) (w 66) (turned s).f ∧
      Low (i + 2) (w 72) (turned s).g ∧ (w 72 + H * w 66).setWidth c = 0 ∧
      (w 65).toNat = H.toNat % 2 ^ min L c := by
    have f_word : (w 1).toNat % 2 = 1 := flow.odd_register (by omega) h.f_odd
    have g_word : (w 8).toNat % 2 = 1 := glow.odd_register (by omega) g_odd
    by_cases sign : s.eta < 0
    · have flag : w 10 = 1#64 := by
        have negative : BitVec.slt (w 9) 0#64 = true := by
          rw [BitVec.slt, eta_value]; exact decide_eq_true sign
        rw [n10, negative]; rfl
      have other : (w 10 == 0#64) = false := by rw [flag]; rfl
      have turn : turned s = ⟨-s.eta, s.g, -s.f⟩ := ite_eq_left sign
      have flip : w 11 = 0#64 - w 9 := by
        rw [n11, parts, BitVec.zero_sub, BitVec.neg_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
      have eta' : (w 11).toInt = -s.eta := by
        rw [flip, toInt_sub_small] <;> rw [BitVec.toInt_zero, eta_value] <;> omega
      have same : w 13 = w 11 := by
        rw [n13, n12, sext32_small] <;> omega
      have less : w 17 = if -s.eta < i then 1#64 else 0#64 := by
        rw [n17, same, BitVec.slt, eta', i_value]
        by_cases lt : -s.eta < (i : Int) <;> simp [lt]
      have length' : w 21 = BitVec.ofNat 64 L := by
        rw [n21, less]
        by_cases lt : -s.eta < (i : Int)
        · have sum : (w 13 + 1#64).toInt = -s.eta + 1 := by
            rw [toInt_add_small] <;> rw [same, eta', show (1#64).toInt = 1 from rfl] <;> omega
          have keep : w 20 = w 18 := by
            rw [n20, n19, sext32_small] <;> rw [n18, sum] <;> omega
          rw [ite_eq_left lt, show (1#64 == 0#64) = false from rfl, Bool.cond_false, keep, n18]
          apply eq_count
          rw [sum, L_def, turn]
          dsimp only
          omega
        · rw [ite_eq_right lt, beq_self_eq_true, Bool.cond_true, i_word, L_def, turn]
          congr 1
          dsimp only
          omega
      have shift : w 25 = 64#64 - w 21 := by
        have value : (64#64 - w 21).toInt = 64 - L := by
          rw [length', toInt_sub_small] <;>
            rw [toInt_count (show L < 2 ^ 63 by omega), show (64#64).toInt = 64 from rfl] <;> omega
        rw [n25, n24, sext32_small, n23] <;> rw [n23, value] <;> omega
      have word : w 65 = 18446744073709551615#64 >>> ((64#64 - BitVec.ofNat 64 L) &&& 63#64) &&&
          BitVec.ofNat 64 (2 ^ 6 - 1) &&& w 34 := by
        rw [n65, other, Bool.cond_false, n35, n27, n26, shift, length']
        rfl
      have minus : (w 14).toNat = (0#64 - w 1).toNat := by rw [n14]
      refine ⟨6, w 34, q, r, -u, -v, .inr rfl, (ite_eq_left sign).symm, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [n71, other, Bool.cond_false, q_value]
      · rw [n67, other, Bool.cond_false, r_value]
      · rw [n70, other, Bool.cond_false, n15, toInt_sub_small] <;>
          rw [BitVec.toInt_zero, u_value] <;> have := abs_le.mp one_u <;> omega
      · rw [n69, other, Bool.cond_false, n16, toInt_sub_small] <;>
          rw [BitVec.toInt_zero, v_value] <;> have := abs_le.mp one_v <;> omega
      · rw [n68, other, Bool.cond_false, eta', turn]
      · rw [n66, other, Bool.cond_false, turn]; exact glow
      · rw [n72, other, Bool.cond_false, turn, n14]; exact flow.neg (by omega)
      · have low : (w 34).setWidth 6 =
            (w 14).setWidth 6 * (w 8).setWidth 6 *
              ((w 8).setWidth 6 * (w 8).setWidth 6 - 2#6) := by
          rw [n34, n33, sext32_low _ (by omega), n32, BitVec.setWidth_mul _ _ (by omega), n30, n29,
            sext32_low _ (by omega), n28, BitVec.setWidth_mul _ _ (by omega), n31,
            BitVec.setWidth_add _ _ (by omega), n22, BitVec.setWidth_mul _ _ (by omega),
            show (18446744073709551614#64).setWidth 6 = -2#6 by decide, ← BitVec.sub_eq_add_neg]
        have odd : ((w 8).setWidth 6).toNat % 2 = 1 := by
          rw [BitVec.toNat_setWidth]; omega
        rw [n72, other, Bool.cond_false, n66, other, Bool.cond_false,
          BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_mul _ _ (by omega), low]
        exact inverse6 _ _ odd
      · rw [word, loop_mask _ L_one (by omega) le_rfl]
    · have flag : w 10 = 0#64 := by
        have positive : BitVec.slt (w 9) 0#64 = false := by
          rw [BitVec.slt, eta_value]; exact decide_eq_false sign
        rw [n10, positive]; rfl
      have other : (w 10 == 0#64) = true := by rw [flag]; rfl
      have turn : turned s = s := ite_eq_right sign
      have same : w 37 = w 9 := by
        rw [n37, n36, sext32_small] <;> omega
      have less : w 38 = if s.eta < i then 1#64 else 0#64 := by
        rw [n38, same, BitVec.slt, eta_value, i_value]
        by_cases lt : s.eta < (i : Int) <;> simp [lt]
      have length' : w 42 = BitVec.ofNat 64 L := by
        rw [n42, less]
        by_cases lt : s.eta < (i : Int)
        · have sum : (w 37 + 1#64).toInt = s.eta + 1 := by
            rw [toInt_add_small] <;> rw [same, eta_value, show (1#64).toInt = 1 from rfl] <;> omega
          have keep : w 41 = w 39 := by
            rw [n41, n40, sext32_small] <;> rw [n39, sum] <;> omega
          rw [ite_eq_left lt, show (1#64 == 0#64) = false from rfl, Bool.cond_false, keep, n39]
          apply eq_count
          rw [sum, L_def, turn]
          omega
        · rw [ite_eq_right lt, beq_self_eq_true, Bool.cond_true, i_word, L_def, turn]
          congr 1
          omega
      have shift : w 57 = 64#64 - w 42 := by
        have value : (64#64 - w 42).toInt = 64 - L := by
          rw [length', toInt_sub_small] <;>
            rw [toInt_count (show L < 2 ^ 63 by omega), show (64#64).toInt = 64 from rfl] <;> omega
        rw [n57, n56, sext32_small, n55] <;> rw [n55, value] <;> omega
      have word : w 65 = 18446744073709551615#64 >>> ((64#64 - BitVec.ofNat 64 L) &&& 63#64) &&&
          BitVec.ofNat 64 (2 ^ 4 - 1) &&& w 62 := by
        rw [n65, other, Bool.cond_true, n63, n59, n58, shift, length']
        rfl
      refine ⟨4, w 62, u, v, q, r, .inl rfl, (ite_eq_right sign).symm, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [n71, other, Bool.cond_true, u_value]
      · rw [n67, other, Bool.cond_true, v_value]
      · rw [n70, other, Bool.cond_true, q_value]
      · rw [n69, other, Bool.cond_true, r_value]
      · rw [n68, other, Bool.cond_true, eta_value, turn]
      · rw [n66, other, Bool.cond_true, turn]; exact flow
      · rw [n72, other, Bool.cond_true, turn]; exact glow
      · have shifted : (w 47).setWidth 4 = ((w 1).setWidth 4 + 1#4) <<< 1 := by
          have bits (x : Word) : (BitVec.sshiftRight' (BitVec.sshiftRight'
              (x <<< (32#64 &&& 63#64)) (32#64 &&& 63#64) <<< (33#64 &&& 63#64))
              (32#64 &&& 63#64)).setWidth 4 = (x.setWidth 4) <<< 1 := by
            change ((((x <<< 32).sshiftRight 32) <<< 33).sshiftRight 32).setWidth 4 =
              (x.setWidth 4) <<< 1
            bv_decide
          rw [n47, n46, n45, n44, bits, n43, BitVec.setWidth_add _ _ (by omega)]
          rfl
        have low : (w 62).setWidth 4 = -((((w 1).setWidth 4 +
            ((((w 1).setWidth 4 + 1#4) <<< 1) &&& 8#4)) * (w 8).setWidth 4)) := by
          rw [n62, n61, sext32_low _ (by omega), n60, BitVec.zero_sub,
            BitVec.setWidth_neg_of_le (by omega), n54, n53, sext32_low _ (by omega), n52,
            BitVec.setWidth_mul _ _ (by omega), n51, n50, sext32_low _ (by omega), n49,
            BitVec.setWidth_add _ _ (by omega), n48, BitVec.setWidth_and, shifted]
          rfl
        have odd : ((w 1).setWidth 4).toNat % 2 = 1 := by
          rw [BitVec.toNat_setWidth]; omega
        rw [n72, other, Bool.cond_true, n66, other, Bool.cond_true,
          BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_mul _ _ (by omega), low]
        exact inverse4 _ _ odd
      · rw [word, loop_mask _ L_one (by omega) (by omega)]
  -- The zeros of the sum.
  have shiftI : (w 3 &&& 63#64).toNat = i := by
    rw [i_word, BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  have guard : w 78 = 18446744073709551615#64 <<< i ||| w 77 := by
    rw [n78, n75, BitVec.shiftLeft_eq', shiftI]
  have nonzero : w 78 ≠ 0 := by
    intro zero'
    have bit := congrArg (fun x : Word => x.getLsbD i) (guard.symm.trans zero')
    simp [show i < 64 by omega] at bit
  obtain ⟨z, z_small, found, div, odd⟩ := zeros _ nonzero
  have z_word : w 82 = BitVec.ofNat 64 z := by
    rw [n82]; exact found
  rw [guard] at div odd
  obtain ⟨z_le, z_div, z_odd⟩ := zeros_bounded (show i < 64 by omega) div odd
  have sum : w 77 = w 72 + w 65 * w 66 := by rw [n77, n74, BitVec.add_comm]
  have k_div : 2 ^ min L c ∣ (w 77).toNat := by
    rw [sum]
    exact cancelled zero multiple (min_le_right _ _) (by omega)
  have k_le : min L c ≤ z := by
    by_contra less
    have next : 2 ^ (z + 1) ∣ (w 77).toNat := (pow_dvd_pow 2 (by omega)).trans k_div
    have := z_odd (by omega)
    rw [pow_succ] at next
    have two := Nat.dvd_div_of_mul_dvd next
    omega
  have multiple_small : (w 65).toNat < 2 ^ min L c :=
    multiple ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have multiple_le : (w 65).toNat < 64 :=
    lt_of_lt_of_le multiple_small (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show min L c ≤ 6 by omega))
  have multiple_int : (w 65).toInt = (w 65).toNat := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  have total : Low (i + 2) (w 77) ((turned s).g + (w 65).toNat * (turned s).f) := by
    rw [sum]
    exact new_g.add_mul new_f rfl (by omega)
  have z_int : (2 : Int) ^ z ∣ (turned s).g + (w 65).toNat * (turned s).f :=
    total.dvd (by omega) z_div
  have next := Batch.cancel (k := min L c) (z := z) (w := ((w 65).toNat : Int)) h.batch g_odd
    (by omega) (by omega) k_le z_le (by omega) (by exact_mod_cast multiple_small) z_int matrix
  -- The bounds of the new matrix.
  have grow : (2 : Int) ^ (62 - (i - z)) ≤ 2 ^ 62 := pow_le_pow_right₀ (by decide) (by omega)
  have first := next.first.trans grow
  have second := next.second.trans grow
  have u_size := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) first)
  have v_size := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) first)
  have q_size := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) second)
  have r_size := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) second)
  -- The new registers.
  have results : divsteps.extract.outs =
      [.node 84, .node 66, .node 90, .node 87, .node 68, .node 81, .node 80, .node 89, .node 88,
        .node 91, .const 0x6a9c64] := by
    decide +kernel
  have out (j n : Nat) (at_ : divsteps.extract.outs[j]? = some (.node n)) :
      divsteps.extract.eval F args j = w n := trace.out (a := .node n) at_
  have o0 := out 0 84 (by rw [results]; rfl)
  have o1 := out 1 66 (by rw [results]; rfl)
  have o2 := out 2 90 (by rw [results]; rfl)
  have o3 := out 3 87 (by rw [results]; rfl)
  have o4 := out 4 68 (by rw [results]; rfl)
  have o5 := out 5 81 (by rw [results]; rfl)
  have o6 := out 6 80 (by rw [results]; rfl)
  have o7 := out 7 89 (by rw [results]; rfl)
  have o8 := out 8 88 (by rw [results]; rfl)
  have o9 := out 9 91 (by rw [results]; rfl)
  have shiftZ : (w 82 &&& 63#64).toNat = z := by
    rw [z_word, BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  have z_value : (w 82).toInt = z := by rw [z_word]; exact toInt_count (by omega)
  have z_kept : w 84 = BitVec.ofNat 64 z := by
    rw [n84, n83, sext32_small, z_word] <;> omega
  have z_new : (w 84).toInt = z := by rw [z_kept]; exact toInt_count (by omega)
  have left : (w 3 - w 82).toInt = (i - z : Nat) := by
    rw [toInt_sub_small] <;> rw [i_value, z_value] <;> omega
  have left_word : w 87 = w 85 := by
    rw [n87, n86, sext32_small] <;> rw [n85, left] <;> omega
  have halved : w 88 = w 77 >>> z := by rw [n88, BitVec.ushiftRight_eq', shiftZ]
  have new_low : Low (i - z + 2) (w 88)
      (((turned s).g + (w 65).toNat * (turned s).f) / 2 ^ z) := by
    rw [halved, show i - z + 2 = i + 2 - z by omega]
    exact total.halve (by omega) z_div z_int
  have turn_odd : (turned s).f % 2 = 1 := by
    have := h.f_odd
    unfold turned
    split
    · exact g_odd
    · exact this
  refine ⟨_, i - z, _, _, _, _, by omega, ⟨next, turn_odd, fun some => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩⟩
  · refine new_low.odd (by omega) ?_
    rw [halved, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact z_odd (by omega)
  · rw [o3, left_word, n85]; exact left
  · rw [o7, n89, BitVec.shiftLeft_eq', shiftZ, toInt_shift] <;> rw [new_u] <;> omega
  · rw [o2, n90, BitVec.shiftLeft_eq', shiftZ, toInt_shift] <;> rw [new_v] <;> omega
  · rw [o6, n80, n76, toInt_add_mul] <;> rw [new_q, new_u, multiple_int] <;> omega
  · rw [o5, n81, n79, toInt_add_mul] <;> rw [new_r, new_v, multiple_int] <;> omega
  · change (divsteps.extract.eval F args 9).toInt = (turned s).eta - z
    rw [o9, n91, toInt_sub_small] <;> rw [new_eta, z_new] <;> omega
  · rw [o9, o4, o0]; exact n91
  · rw [o1]; exact new_f.fewer (by omega)
  · rw [o8]; exact new_low

end BtcLean.Impl.ISA.RV64.CoreSecp
