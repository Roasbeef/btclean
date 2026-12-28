import BtcLean.Impl.ISA.RV64.CoreSecp.ModinvUpdate

/-!
  # The helpers of the modular inverse of Bitcoin Core that have no loops

  `secp256k1_modinv64_normalize_62` brings a number into the range from zero to the modulus and
  negates it if asked. `secp256k1_scalar_to_signed62` writes a scalar as limbs of 62 bits.

  Checked claims:
  * `normalize62_normalizes`: the linked code gives the number, or its negation, modulo the modulus
    in limbs of 62 bits.
  * `toSigned62_value`: the linked code gives limbs of 62 bits with the value of the scalar.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.Btcd.RiscV (Word)

/-- `secp256k1_modinv64_normalize_62`. The arguments are the limbs of the number, the limbs of the
modulus, the inverse of the modulus and the word whose sign asks for the negation. -/
def normalize62 : Function where
  entry := 0x6a3e1a
  number := 61
  objects := [{ reg := 10, words := 5, read := true, written := true },
    { reg := 12, words := 6, read := true, written := false }]
  scalars := [11]
  sp := 2
  frame := 8
  result := none
  kept := saved
  code := modinv64Normalize62Code
  pools := []
  callees := []
  joins := []

read_function normalize62 4000

/-- The bounds of the arguments of the normalization. -/
def NormalizeInput (a : Nat → Int) : Prop :=
  (∀ i ∈ [0, 1, 2, 3], -(2 ^ 62) < a i ∧ a i < 2 ^ 62) ∧ |a 4| ≤ 2 ^ 20 ∧
    (∀ i ∈ [5, 6, 7, 8], |a i| ≤ 2 ^ 62 - 4) ∧ |a 9| ≤ 2 ^ 20 ∧
    2 ^ 248 ≤ value62 (a 5) (a 6) (a 7) (a 8) (a 9) ∧
    -(2 * value62 (a 5) (a 6) (a 7) (a 8) (a 9)) < value62 (a 0) (a 1) (a 2) (a 3) (a 4) ∧
    value62 (a 0) (a 1) (a 2) (a 3) (a 4) < value62 (a 5) (a 6) (a 7) (a 8) (a 9)

set_option maxRecDepth 100000 in
/-- The result is the number, or its negation, modulo the modulus. -/
theorem normalize62_normalizes (F : Calls) (args : List Word) (length : args.length = 12)
    (input : NormalizeInput fun i => (args.getD i 0).toInt) :
    let a := fun i => (args.getD i 0).toInt
    let out := fun j => (normalize62.extract.eval F args j).toInt
    let m := value62 (a 5) (a 6) (a 7) (a 8) (a 9)
    let r := value62 (a 0) (a 1) (a 2) (a 3) (a 4)
    let v := value62 (out 0) (out 1) (out 2) (out 3) (out 4)
    (∃ k : Int, v = (if a 11 < 0 then -r else r) + k * m) ∧ 0 ≤ v ∧ v < m ∧
      ∀ j < 4, 0 ≤ out j ∧ out j < 2 ^ 62 := by
  intro a out m r v
  have trace : Trace F normalize62.extract 68 args (wordOf F args normalize62.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args normalize62.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 12) : a i = (w i).toInt := by
    change (args.getD i 0).toInt = _
    rw [trace.arg i (length ▸ lt)]
  obtain ⟨limbs, top4, modulus, top9, large, below, above⟩ := input
  change 2 ^ 248 ≤ value62 (a 5) (a 6) (a 7) (a 8) (a 9) at large
  change -(2 * value62 (a 5) (a 6) (a 7) (a 8) (a 9)) <
    value62 (a 0) (a 1) (a 2) (a 3) (a 4) at below
  change value62 (a 0) (a 1) (a 2) (a 3) (a 4) < value62 (a 5) (a 6) (a 7) (a 8) (a 9) at above
  change ∀ i ∈ [0, 1, 2, 3], -(2 ^ 62) < a i ∧ a i < 2 ^ 62 at limbs
  change |a 4| ≤ 2 ^ 20 at top4
  change ∀ i ∈ [5, 6, 7, 8], |a i| ≤ 2 ^ 62 - 4 at modulus
  change |a 9| ≤ 2 ^ 20 at top9
  simp only [argument 0 (by decide), argument 1 (by decide), argument 2 (by decide),
    argument 3 (by decide), argument 4 (by decide), argument 5 (by decide),
    argument 6 (by decide), argument 7 (by decide), argument 8 (by decide),
    argument 9 (by decide)] at large below above
  have r0 : -(2 ^ 62) < (w 0).toInt ∧ (w 0).toInt < 2 ^ 62 :=
    argument 0 (by decide) ▸ limbs 0 (by decide)
  have r1 : -(2 ^ 62) < (w 1).toInt ∧ (w 1).toInt < 2 ^ 62 :=
    argument 1 (by decide) ▸ limbs 1 (by decide)
  have r2 : -(2 ^ 62) < (w 2).toInt ∧ (w 2).toInt < 2 ^ 62 :=
    argument 2 (by decide) ▸ limbs 2 (by decide)
  have r3 : -(2 ^ 62) < (w 3).toInt ∧ (w 3).toInt < 2 ^ 62 :=
    argument 3 (by decide) ▸ limbs 3 (by decide)
  have r4 : -(2 ^ 20) ≤ (w 4).toInt ∧ (w 4).toInt ≤ 2 ^ 20 :=
    argument 4 (by decide) ▸ abs_le.mp top4
  have q5 : -(2 ^ 62 - 4) ≤ (w 5).toInt ∧ (w 5).toInt ≤ 2 ^ 62 - 4 :=
    argument 5 (by decide) ▸ abs_le.mp (modulus 5 (by decide))
  have q6 : -(2 ^ 62 - 4) ≤ (w 6).toInt ∧ (w 6).toInt ≤ 2 ^ 62 - 4 :=
    argument 6 (by decide) ▸ abs_le.mp (modulus 6 (by decide))
  have q7 : -(2 ^ 62 - 4) ≤ (w 7).toInt ∧ (w 7).toInt ≤ 2 ^ 62 - 4 :=
    argument 7 (by decide) ▸ abs_le.mp (modulus 7 (by decide))
  have q8 : -(2 ^ 62 - 4) ≤ (w 8).toInt ∧ (w 8).toInt ≤ 2 ^ 62 - 4 :=
    argument 8 (by decide) ▸ abs_le.mp (modulus 8 (by decide))
  have q9 : -(2 ^ 20) ≤ (w 9).toInt ∧ (w 9).toInt ≤ 2 ^ 20 :=
    argument 9 (by decide) ▸ abs_le.mp top9
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [64, 65, 66, 67, 68]
  have mk0 : (w 14).toInt = if (w 4).toInt < 0 then (w 5).toInt else 0 := by
    rw [n14, n12]; exact sign_mask _ _
  have b0 : (w 15).toInt = (w 0).toInt + (w 14).toInt ∧
      -(2 ^ 63) < (w 15).toInt ∧ (w 15).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 63) < (w 0).toInt + (w 14).toInt ∧
        (w 0).toInt + (w 14).toInt < 2 ^ 63 - 3 := by
      rw [mk0]; split <;> omega
    have sum : (w 15).toInt = (w 0).toInt + (w 14).toInt := by
      rw [show w 15 = w 14 + w 0 from n15, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have mk1 : (w 16).toInt = if (w 4).toInt < 0 then (w 6).toInt else 0 := by
    rw [n16, n12]; exact sign_mask _ _
  have b1 : (w 18).toInt = (w 1).toInt + (w 16).toInt ∧
      -(2 ^ 63) < (w 18).toInt ∧ (w 18).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 63) < (w 1).toInt + (w 16).toInt ∧
        (w 1).toInt + (w 16).toInt < 2 ^ 63 - 3 := by
      rw [mk1]; split <;> omega
    have sum : (w 18).toInt = (w 1).toInt + (w 16).toInt := by
      rw [show w 18 = w 16 + w 1 from n18, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have mk2 : (w 21).toInt = if (w 4).toInt < 0 then (w 7).toInt else 0 := by
    rw [n21, n12]; exact sign_mask _ _
  have b2 : (w 23).toInt = (w 2).toInt + (w 21).toInt ∧
      -(2 ^ 63) < (w 23).toInt ∧ (w 23).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 63) < (w 2).toInt + (w 21).toInt ∧
        (w 2).toInt + (w 21).toInt < 2 ^ 63 - 3 := by
      rw [mk2]; split <;> omega
    have sum : (w 23).toInt = (w 2).toInt + (w 21).toInt := by
      rw [show w 23 = w 21 + w 2 from n23, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have mk3 : (w 27).toInt = if (w 4).toInt < 0 then (w 8).toInt else 0 := by
    rw [n27, n12]; exact sign_mask _ _
  have b3 : (w 29).toInt = (w 3).toInt + (w 27).toInt ∧
      -(2 ^ 63) < (w 29).toInt ∧ (w 29).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 63) < (w 3).toInt + (w 27).toInt ∧
        (w 3).toInt + (w 27).toInt < 2 ^ 63 - 3 := by
      rw [mk3]; split <;> omega
    have sum : (w 29).toInt = (w 3).toInt + (w 27).toInt := by
      rw [show w 29 = w 27 + w 3 from n29, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have mk4 : (w 33).toInt = if (w 4).toInt < 0 then (w 9).toInt else 0 := by
    rw [n33, n12]; exact sign_mask _ _
  have b4 : (w 35).toInt = (w 4).toInt + (w 33).toInt ∧
      -(2 ^ 63) < (w 35).toInt ∧ (w 35).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 63) < (w 4).toInt + (w 33).toInt ∧
        (w 4).toInt + (w 33).toInt < 2 ^ 63 - 3 := by
      rw [mk4]; split <;> omega
    have sum : (w 35).toInt = (w 4).toInt + (w 33).toInt := by
      rw [show w 35 = w 33 + w 4 from n35, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have c0 : (w 19).toInt = if (w 11).toInt < 0 then -(w 15).toInt else (w 15).toInt := by
    rw [n19, n17, n13]; exact sign_negate _ _ b0.2.1
  have s0 : -(2 ^ 63) + 2 < (w 19).toInt ∧ (w 19).toInt < 2 ^ 63 - 2 := by
    have := b0.2
    rw [c0]; split <;> omega
  have c1 : (w 22).toInt = if (w 11).toInt < 0 then -(w 18).toInt else (w 18).toInt := by
    rw [n22, n20, n13]; exact sign_negate _ _ b1.2.1
  have s1 : -(2 ^ 63) + 2 < (w 22).toInt ∧ (w 22).toInt < 2 ^ 63 - 2 := by
    have := b1.2
    rw [c1]; split <;> omega
  have c2 : (w 28).toInt = if (w 11).toInt < 0 then -(w 23).toInt else (w 23).toInt := by
    rw [n28, n26, n13]; exact sign_negate _ _ b2.2.1
  have s2 : -(2 ^ 63) + 2 < (w 28).toInt ∧ (w 28).toInt < 2 ^ 63 - 2 := by
    have := b2.2
    rw [c2]; split <;> omega
  have c3 : (w 34).toInt = if (w 11).toInt < 0 then -(w 29).toInt else (w 29).toInt := by
    rw [n34, n32, n13]; exact sign_negate _ _ b3.2.1
  have s3 : -(2 ^ 63) + 2 < (w 34).toInt ∧ (w 34).toInt < 2 ^ 63 - 2 := by
    have := b3.2
    rw [c3]; split <;> omega
  have c4 : (w 39).toInt = if (w 11).toInt < 0 then -(w 35).toInt else (w 35).toInt := by
    rw [n39, n38, n13]; exact sign_negate _ _ b4.2.1
  have s4 : -(2 ^ 63) + 2 < (w 39).toInt ∧ (w 39).toInt < 2 ^ 63 - 2 := by
    have := b4.2
    rw [c4]; split <;> omega
  have d0 : (w 43).toInt = (w 19).toInt % 2 ^ 62 := by rw [n43]; exact low62 _
  have k0 : (w 24).toInt = (w 19).toInt / 2 ^ 62 := by rw [n24]; exact high62 _
  have t1 : (w 25).toInt = (w 22).toInt + (w 24).toInt := by
    rw [n25]; exact toInt_add_small (by omega) (by omega)
  have d1 : (w 45).toInt = (w 25).toInt % 2 ^ 62 := by rw [n45]; exact low62 _
  have k1 : (w 30).toInt = (w 25).toInt / 2 ^ 62 := by rw [n30]; exact high62 _
  have t2 : (w 31).toInt = (w 28).toInt + (w 30).toInt := by
    rw [n31]; exact toInt_add_small (by omega) (by omega)
  have d2 : (w 51).toInt = (w 31).toInt % 2 ^ 62 := by rw [n51]; exact low62 _
  have k2 : (w 36).toInt = (w 31).toInt / 2 ^ 62 := by rw [n36]; exact high62 _
  have t3 : (w 37).toInt = (w 34).toInt + (w 36).toInt := by
    rw [n37]; exact toInt_add_small (by omega) (by omega)
  have d3 : (w 55).toInt = (w 37).toInt % 2 ^ 62 := by rw [n55]; exact low62 _
  have k3 : (w 40).toInt = (w 37).toInt / 2 ^ 62 := by rw [n40]; exact high62 _
  have small4 : -(2 ^ 21) ≤ (w 39).toInt ∧ (w 39).toInt ≤ 2 ^ 21 := by
    have size : -(2 ^ 21) ≤ (w 35).toInt ∧ (w 35).toInt ≤ 2 ^ 21 := by
      rw [b4.1, mk4]; split <;> omega
    rw [c4]; split <;> omega
  have t4 : (w 41).toInt = (w 39).toInt + (w 40).toInt := by
    rw [n41, BitVec.add_comm]; exact toInt_add_small (by omega) (by omega)
  have first : value62 (w 43).toInt (w 45).toInt (w 51).toInt (w 55).toInt (w 41).toInt =
      value62 (w 19).toInt (w 22).toInt (w 28).toInt (w 34).toInt (w 39).toInt :=
    carried (k0 := (w 24).toInt) (k1 := (w 30).toInt) (k2 := (w 36).toInt) (k3 := (w 40).toInt)
      (by omega) (by omega) (by omega) (by omega) t4
  have signed : value62 (w 19).toInt (w 22).toInt (w 28).toInt (w 34).toInt (w 39).toInt =
      if (w 11).toInt < 0 then
        -value62 (w 15).toInt (w 18).toInt (w 23).toInt (w 29).toInt (w 35).toInt
      else value62 (w 15).toInt (w 18).toInt (w 23).toInt (w 29).toInt (w 35).toInt := by
    rw [c0, c1, c2, c3, c4]
    split <;> unfold value62 <;> omega
  have added : value62 (w 15).toInt (w 18).toInt (w 23).toInt (w 29).toInt (w 35).toInt =
      value62 (w 0).toInt (w 1).toInt (w 2).toInt (w 3).toInt (w 4).toInt +
        if (w 4).toInt < 0 then
          value62 (w 5).toInt (w 6).toInt (w 7).toInt (w 8).toInt (w 9).toInt
        else 0 := by
    rw [b0.1, b1.1, b2.1, b3.1, b4.1, mk0, mk1, mk2, mk3, mk4]
    split <;> unfold value62 <;> omega
  have inner : -value62 (w 5).toInt (w 6).toInt (w 7).toInt (w 8).toInt (w 9).toInt <
        value62 (w 15).toInt (w 18).toInt (w 23).toInt (w 29).toInt (w 35).toInt ∧
      value62 (w 15).toInt (w 18).toInt (w 23).toInt (w 29).toInt (w 35).toInt <
        value62 (w 5).toInt (w 6).toInt (w 7).toInt (w 8).toInt (w 9).toInt := by
    rw [added]
    unfold value62 at large below above ⊢
    split <;> omega
  have negative : (w 41).toInt < 0 ↔
      value62 (w 43).toInt (w 45).toInt (w 51).toInt (w 55).toInt (w 41).toInt < 0 := by
    unfold value62
    omega
  have ml0 : (w 44).toInt = if (w 41).toInt < 0 then (w 5).toInt else 0 := by
    rw [n44, n42]; exact sign_mask _ _
  have ml1 : (w 47).toInt = if (w 41).toInt < 0 then (w 6).toInt else 0 := by
    rw [n47, n42]; exact sign_mask _ _
  have ml2 : (w 52).toInt = if (w 41).toInt < 0 then (w 7).toInt else 0 := by
    rw [n52, n42]; exact sign_mask _ _
  have ml3 : (w 57).toInt = if (w 41).toInt < 0 then (w 8).toInt else 0 := by
    rw [n57, n42]; exact sign_mask _ _
  have ml4 : (w 61).toInt = if (w 41).toInt < 0 then (w 9).toInt else 0 := by
    rw [n61, n42]; exact sign_mask _ _
  have e0 : (w 46).toInt = (w 43).toInt + (w 44).toInt ∧
      -(2 ^ 62) ≤ (w 46).toInt ∧ (w 46).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 62) ≤ (w 43).toInt + (w 44).toInt ∧
        (w 43).toInt + (w 44).toInt < 2 ^ 63 - 3 := by
      rw [ml0]; split <;> omega
    have sum : (w 46).toInt = (w 43).toInt + (w 44).toInt := by
      rw [show w 46 = w 44 + w 43 from n46, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have e1 : (w 48).toInt = (w 45).toInt + (w 47).toInt ∧
      -(2 ^ 62) ≤ (w 48).toInt ∧ (w 48).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 62) ≤ (w 45).toInt + (w 47).toInt ∧
        (w 45).toInt + (w 47).toInt < 2 ^ 63 - 3 := by
      rw [ml1]; split <;> omega
    have sum : (w 48).toInt = (w 45).toInt + (w 47).toInt := by
      rw [show w 48 = w 47 + w 45 from n48, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have e2 : (w 53).toInt = (w 51).toInt + (w 52).toInt ∧
      -(2 ^ 62) ≤ (w 53).toInt ∧ (w 53).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 62) ≤ (w 51).toInt + (w 52).toInt ∧
        (w 51).toInt + (w 52).toInt < 2 ^ 63 - 3 := by
      rw [ml2]; split <;> omega
    have sum : (w 53).toInt = (w 51).toInt + (w 52).toInt := by
      rw [show w 53 = w 52 + w 51 from n53, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have e3 : (w 58).toInt = (w 55).toInt + (w 57).toInt ∧
      -(2 ^ 62) ≤ (w 58).toInt ∧ (w 58).toInt < 2 ^ 63 - 3 := by
    have size : -(2 ^ 62) ≤ (w 55).toInt + (w 57).toInt ∧
        (w 55).toInt + (w 57).toInt < 2 ^ 63 - 3 := by
      rw [ml3]; split <;> omega
    have sum : (w 58).toInt = (w 55).toInt + (w 57).toInt := by
      rw [show w 58 = w 57 + w 55 from n58, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have top : -(2 ^ 22) ≤ (w 41).toInt ∧ (w 41).toInt ≤ 2 ^ 22 := by omega
  have e4 : (w 62).toInt = (w 41).toInt + (w 61).toInt ∧
      -(2 ^ 23) ≤ (w 62).toInt ∧ (w 62).toInt ≤ 2 ^ 23 := by
    have size : -(2 ^ 23) ≤ (w 41).toInt + (w 61).toInt ∧
        (w 41).toInt + (w 61).toInt ≤ 2 ^ 23 := by
      rw [ml4]; split <;> omega
    have sum : (w 62).toInt = (w 41).toInt + (w 61).toInt := by
      rw [show w 62 = w 61 + w 41 from n62, BitVec.add_comm]
      exact toInt_add_small (by omega) (by omega)
    exact ⟨sum, sum ▸ size.1, sum ▸ size.2⟩
  have f0 : (w 64).toInt = (w 46).toInt % 2 ^ 62 := by rw [n64]; exact low62 _
  have h0 : (w 49).toInt = (w 46).toInt / 2 ^ 62 := by rw [n49]; exact high62 _
  have u1 : (w 50).toInt = (w 48).toInt + (w 49).toInt := by
    rw [show w 50 = w 49 + w 48 from n50, BitVec.add_comm]
    exact toInt_add_small (by omega) (by omega)
  have f1 : (w 65).toInt = (w 50).toInt % 2 ^ 62 := by rw [n65]; exact low62 _
  have h1 : (w 54).toInt = (w 50).toInt / 2 ^ 62 := by rw [n54]; exact high62 _
  have u2 : (w 56).toInt = (w 53).toInt + (w 54).toInt := by
    rw [show w 56 = w 54 + w 53 from n56, BitVec.add_comm]
    exact toInt_add_small (by omega) (by omega)
  have f2 : (w 66).toInt = (w 56).toInt % 2 ^ 62 := by rw [n66]; exact low62 _
  have h2 : (w 59).toInt = (w 56).toInt / 2 ^ 62 := by rw [n59]; exact high62 _
  have u3 : (w 60).toInt = (w 58).toInt + (w 59).toInt := by
    rw [show w 60 = w 59 + w 58 from n60, BitVec.add_comm]
    exact toInt_add_small (by omega) (by omega)
  have f3 : (w 67).toInt = (w 60).toInt % 2 ^ 62 := by rw [n67]; exact low62 _
  have h3 : (w 63).toInt = (w 60).toInt / 2 ^ 62 := by rw [n63]; exact high62 _
  have u4 : (w 68).toInt = (w 62).toInt + (w 63).toInt := by
    rw [show w 68 = w 63 + w 62 from n68, BitVec.add_comm]
    exact toInt_add_small (by omega) (by omega)
  have second : value62 (w 64).toInt (w 65).toInt (w 66).toInt (w 67).toInt (w 68).toInt =
      value62 (w 46).toInt (w 48).toInt (w 53).toInt (w 58).toInt (w 62).toInt :=
    carried (k0 := (w 49).toInt) (k1 := (w 54).toInt) (k2 := (w 59).toInt) (k3 := (w 63).toInt)
      (by omega) (by omega) (by omega) (by omega) u4
  have again : value62 (w 46).toInt (w 48).toInt (w 53).toInt (w 58).toInt (w 62).toInt =
      value62 (w 43).toInt (w 45).toInt (w 51).toInt (w 55).toInt (w 41).toInt +
        if (w 41).toInt < 0 then
          value62 (w 5).toInt (w 6).toInt (w 7).toInt (w 8).toInt (w 9).toInt
        else 0 := by
    rw [e0.1, e1.1, e2.1, e3.1, e4.1, ml0, ml1, ml2, ml3, ml4]
    split <;> unfold value62 <;> omega
  have results : normalize62.extract.outs =
      [.node 64, .node 65, .node 66, .node 67, .node 68] := by decide +kernel
  have o0 : normalize62.extract.eval F args 0 = w 64 :=
    trace.out (a := .node 64) (by rw [results]; rfl)
  have o1 : normalize62.extract.eval F args 1 = w 65 :=
    trace.out (a := .node 65) (by rw [results]; rfl)
  have o2 : normalize62.extract.eval F args 2 = w 66 :=
    trace.out (a := .node 66) (by rw [results]; rfl)
  have o3 : normalize62.extract.eval F args 3 = w 67 :=
    trace.out (a := .node 67) (by rw [results]; rfl)
  have o4 : normalize62.extract.eval F args 4 = w 68 :=
    trace.out (a := .node 68) (by rw [results]; rfl)
  have value : v = value62 (w 64).toInt (w 65).toInt (w 66).toInt (w 67).toInt
      (w 68).toInt := by
    change value62 (normalize62.extract.eval F args 0).toInt _ _ _ _ = _
    change value62 _ (normalize62.extract.eval F args 1).toInt
      (normalize62.extract.eval F args 2).toInt (normalize62.extract.eval F args 3).toInt
      (normalize62.extract.eval F args 4).toInt = _
    rw [o0, o1, o2, o3, o4]
  have mv : m = value62 (w 5).toInt (w 6).toInt (w 7).toInt (w 8).toInt (w 9).toInt := by
    simp only [m, argument 5 (by decide), argument 6 (by decide), argument 7 (by decide),
      argument 8 (by decide), argument 9 (by decide)]
  have rv : r = value62 (w 0).toInt (w 1).toInt (w 2).toInt (w 3).toInt (w 4).toInt := by
    simp only [r, argument 0 (by decide), argument 1 (by decide), argument 2 (by decide),
      argument 3 (by decide), argument 4 (by decide)]
  have total : v = value62 (w 43).toInt (w 45).toInt (w 51).toInt (w 55).toInt (w 41).toInt +
      if (w 41).toInt < 0 then m else 0 := by
    rw [value, second, again, mv]
  have middle : value62 (w 43).toInt (w 45).toInt (w 51).toInt (w 55).toInt (w 41).toInt =
      if (w 11).toInt < 0 then -(r + if (w 4).toInt < 0 then m else 0)
      else r + if (w 4).toInt < 0 then m else 0 := by
    rw [first, signed, added, rv, mv]
  have range : -m < value62 (w 43).toInt (w 45).toInt (w 51).toInt (w 55).toInt (w 41).toInt ∧
      value62 (w 43).toInt (w 45).toInt (w 51).toInt (w 55).toInt (w 41).toInt < m := by
    rw [first, signed, mv]
    split <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [argument 11 (by decide), total, middle]
    by_cases s : (w 11).toInt < 0 <;> by_cases t : (w 4).toInt < 0 <;>
      by_cases u : (w 41).toInt < 0 <;> simp only [s, t, u, ite_true, ite_false]
    exacts [⟨0, by ring⟩, ⟨-1, by ring⟩, ⟨1, by ring⟩, ⟨0, by ring⟩, ⟨2, by ring⟩,
      ⟨1, by ring⟩, ⟨1, by ring⟩, ⟨0, by ring⟩]
  · rw [total]; split <;> omega
  · rw [total]; split <;> omega
  · intro j lt
    match j, lt with
    | 0, _ => change 0 ≤ (normalize62.extract.eval F args 0).toInt ∧ _
              simp only [out, o0, f0]; omega
    | 1, _ => simp only [out, o1, f1]; omega
    | 2, _ => simp only [out, o2, f2]; omega
    | 3, _ => simp only [out, o3, f3]; omega

/-- `secp256k1_scalar_to_signed62`. -/
def toSigned62 : Function where
  entry := 0x6a58a6
  number := 62
  objects := [{ reg := 11, words := 4, read := true, written := false },
    { reg := 10, words := 5, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := scalarToSigned62Code
  pools := []
  callees := []
  joins := []

read_function toSigned62 4000

/-- The low 62 bits of the bits of two words that meet. -/
private theorem joined (x y : Word) (s : Nat) (low : 0 < s) (high : s < 62) :
    ((x >>> (64 - s) ||| y <<< s) &&& 4611686018427387903#64).toNat =
      x.toNat / 2 ^ (64 - s) + y.toNat % 2 ^ (62 - s) * 2 ^ s := by
  have apart : (x >>> (64 - s) ||| y <<< s) = x >>> (64 - s) + y <<< s := by
    symm
    refine BitVec.add_eq_or_of_and_eq_zero _ _ (BitVec.eq_of_getElem_eq fun i lt => ?_)
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
      BitVec.getElem_zero]
    by_cases below : i < s
    · simp [below]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      rfl
  rw [(toInt_low62 _).2, apart, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have one : x.toNat / 2 ^ (64 - s) < 2 ^ s := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show 64 - s + s = 64 by omega]
    exact x.isLt
  have two : y.toNat * 2 ^ s % 2 ^ 64 = y.toNat % 2 ^ (64 - s) * 2 ^ s := by
    rw [show (2 : Nat) ^ 64 = 2 ^ (64 - s) * 2 ^ s by
      rw [← Nat.pow_add, show 64 - s + s = 64 by omega], Nat.mul_mod_mul_right]
  have three : y.toNat % 2 ^ (62 - s) * 2 ^ s + 2 ^ s ≤ 2 ^ 62 := by
    have lt := Nat.mod_lt y.toNat (Nat.two_pow_pos (62 - s))
    have := Nat.mul_le_mul_right (2 ^ s) lt
    rw [← Nat.pow_add, show 62 - s + s = 62 by omega, Nat.succ_mul] at this
    exact this
  have four : y.toNat % 2 ^ (64 - s) * 2 ^ s % 2 ^ 62 = y.toNat % 2 ^ (62 - s) * 2 ^ s := by
    rw [show (2 : Nat) ^ 62 = 2 ^ (62 - s) * 2 ^ s by
      rw [← Nat.pow_add, show 62 - s + s = 62 by omega], Nat.mul_mod_mul_right,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  have five : y.toNat % 2 ^ (64 - s) * 2 ^ s + 2 ^ s ≤ 2 ^ 64 := by
    have lt := Nat.mod_lt y.toNat (Nat.two_pow_pos (64 - s))
    have := Nat.mul_le_mul_right (2 ^ s) lt
    rw [← Nat.pow_add, show 64 - s + s = 64 by omega, Nat.succ_mul] at this
    exact this
  rw [two, Nat.mod_eq_of_lt (a := x.toNat / 2 ^ (64 - s) + _) (by omega),
    Nat.add_mod, four, Nat.mod_eq_of_lt (a := x.toNat / 2 ^ (64 - s)) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The result has the value of the scalar. -/
theorem toSigned62_value (F : Calls) (args : List Word) (length : args.length = 4) :
    let a := fun i => (args.getD i 0).toNat
    let out := fun j => (toSigned62.extract.eval F args j).toNat
    out 0 + 2 ^ 62 * out 1 + 2 ^ 124 * out 2 + 2 ^ 186 * out 3 + 2 ^ 248 * out 4 =
        a 0 + 2 ^ 64 * a 1 + 2 ^ 128 * a 2 + 2 ^ 192 * a 3 ∧
      (∀ j < 4, out j < 2 ^ 62) ∧ out 4 < 2 ^ 8 := by
  intro a out
  have trace : Trace F toSigned62.extract 17 args (wordOf F args toSigned62.extract.ops) :=
    Extract.trace (by rw [length]; decide +kernel)
  revert trace
  generalize wordOf F args toSigned62.extract.ops = w
  intro trace
  have argument (i : Nat) (lt : i < 4) : a i = (w i).toNat := by
    change (args.getD i 0).toNat = _
    rw [trace.arg i (length ▸ lt)]
  tape_cone trace [0, 1, 2, 3] [13, 14, 15, 16, 17]
  have v0 : (w 13).toNat = (w 0).toNat % 2 ^ 62 := by rw [n13]; exact (toInt_low62 _).2
  have v1 : (w 14).toNat = (w 0).toNat / 2 ^ 62 + (w 1).toNat % 2 ^ 60 * 2 ^ 2 := by
    rw [n14, n10, n4, n5]; exact joined (w 0) (w 1) 2 (by decide) (by decide)
  have v2 : (w 15).toNat = (w 1).toNat / 2 ^ 60 + (w 2).toNat % 2 ^ 58 * 2 ^ 4 := by
    rw [n15, n11, n8, n6]
    exact joined (w 1) (w 2) 4 (by decide) (by decide)
  have v3 : (w 16).toNat = (w 2).toNat / 2 ^ 58 + (w 3).toNat % 2 ^ 56 * 2 ^ 6 := by
    rw [n16, n12, n9, n7]
    exact joined (w 2) (w 3) 6 (by decide) (by decide)
  have v4 : (w 17).toNat = (w 3).toNat / 2 ^ 56 := by
    rw [n17]
    exact (BitVec.toNat_ushiftRight ..).trans (Nat.shiftRight_eq_div_pow ..)
  have results : toSigned62.extract.outs =
      [.node 13, .node 14, .node 15, .node 16, .node 17] := by decide +kernel
  have o0 : out 0 = (w 13).toNat :=
    congrArg BitVec.toNat (trace.out (a := .node 13) (by rw [results]; rfl))
  have o1 : out 1 = (w 14).toNat :=
    congrArg BitVec.toNat (trace.out (a := .node 14) (by rw [results]; rfl))
  have o2 : out 2 = (w 15).toNat :=
    congrArg BitVec.toNat (trace.out (a := .node 15) (by rw [results]; rfl))
  have o3 : out 3 = (w 16).toNat :=
    congrArg BitVec.toNat (trace.out (a := .node 16) (by rw [results]; rfl))
  have o4 : out 4 = (w 17).toNat :=
    congrArg BitVec.toNat (trace.out (a := .node 17) (by rw [results]; rfl))
  have s0 := (w 0).isLt
  have s1 := (w 1).isLt
  have s2 := (w 2).isLt
  have s3 := (w 3).isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [o0, o1, o2, o3, o4, argument 0 (by decide), argument 1 (by decide),
      argument 2 (by decide), argument 3 (by decide), v0, v1, v2, v3, v4]
    omega
  · intro j lt
    match j, lt with
    | 0, _ => rw [o0, v0]; omega
    | 1, _ => rw [o1, v1]; omega
    | 2, _ => rw [o2, v2]; omega
    | 3, _ => rw [o3, v3]; omega
  · rw [o4, v4]; omega

end BtcLean.Impl.ISA.RV64.CoreSecp
