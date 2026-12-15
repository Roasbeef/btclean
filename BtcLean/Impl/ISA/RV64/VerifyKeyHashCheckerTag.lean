import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerStart

/-!
  # Selecting the size of a public key

  The checked method loads the tag once and selects one of the two
  valid key sizes. An unknown tag branches directly to the false exit.

  Checked claims:
  * The selected size agrees with the independent SEC1 tag table.
  * The signature, version and script are preserved for the size test.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

/-- The checker has stored all four remaining arguments in preserved
registers and retained the complete bounds of the public key. -/
def CheckerSelected (r q : Nat → Word) (address : Word) (n : Nat) : Prop :=
  CheckerLive r q ∧ q 16 = address ∧ q 17 = address + word n ∧
  q 8 = r 10 ∧ q 9 = r 11 ∧ q 19 = r 13 ∧ q 18 = r 14

/-- The three comparisons of the low byte distinguish the two compressed
tags, the uncompressed tag and the two hybrid tags. -/
theorem tagTests (tag : UInt8) :
    (((((word tag.toNat + -2).truncate 32).signExtend 64 &&& 255).toNat ≤
        (1 : Word).toNat) ↔ tag = 2 ∨ tag = 3) ∧
    (word tag.toNat = 4 ↔ tag = 4) ∧
    ((1 : Word).toNat < (((word tag.toNat + -6).truncate 32).signExtend 64 &&& 255).toNat
      ↔ ¬(tag = 6 ∨ tag = 7)) := by
  have all : ∀ i < 256,
      (((((word i + -2).truncate 32).signExtend 64 &&& 255).toNat ≤
          (1 : Word).toNat) ↔ UInt8.ofNat i = 2 ∨ UInt8.ofNat i = 3) ∧
      (word i = 4 ↔ UInt8.ofNat i = 4) ∧
      ((1 : Word).toNat < (((word i + -6).truncate 32).signExtend 64 &&& 255).toNat
        ↔ ¬(UInt8.ofNat i = 6 ∨ UInt8.ofNat i = 7)) := by decide +kernel
  simpa only [UInt8.ofNat_toNat] using all tag.toNat tag.toNat_lt

/-- The linked tag branches reject unknown tags immediately. For all
recognized tags they select the independent size in both registers. -/
theorem checkerTag {tag : UInt8}
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : CheckerLoaded r q address n)
    (read : DataAccess permissions.readable address 1)
    (first : readLE m address 1 = word tag.toNat) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 48, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + (if Spend.keySize tag = 0 then 106 else 98) ∧
      CheckerSelected r t.regs address n ∧
      (Spend.keySize tag ≠ 0 → t.regs 12 = word (Spend.keySize tag) ∧
        t.regs 15 = word (Spend.keySize tag)) ∧ t.mem = m) := by
  obtain ⟨live, lo, hi, checker, sig, code, version⟩ := held
  rv_window mapped ex
  rw [lo, first]
  refine ⟨read, ?_⟩
  obtain ⟨compressed, plain, hybrid⟩ := tagTests tag
  by_cases small : tag = 2 ∨ tag = 3
  · rw [ite_eq_left (decide_eq_true (compressed.mpr small))]
    rv_window mapped ex
    rw [Spend.keySize, ite_eq_left small, ite_eq_right (by decide)]
    exact ⟨_, .refl, rfl, ⟨live, lo, hi, checker, sig, code, version⟩,
      fun _ => ⟨rfl, rfl⟩, rfl⟩
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, compressed] using small)]
  rv_window mapped ex
  by_cases four : tag = 4
  · rw [ite_eq_left (beq_iff_eq.mpr (plain.mpr four))]
    rv_block mapped 98
    rw [Spend.keySize, ite_eq_right small, ite_eq_left (Or.inl four), ite_eq_right (by decide)]
    exact ⟨_, .refl, rfl, ⟨live, lo, hi, checker, sig, code, version⟩,
      fun _ => ⟨rfl, rfl⟩, rfl⟩
  rw [ite_eq_right (by simpa only [beq_iff_eq, plain] using four)]
  rv_window mapped ex
  by_cases pair : tag = 6 ∨ tag = 7
  · rw [ite_eq_right (by simpa only [decide_eq_true_eq, hybrid, not_not] using pair)]
    rv_block mapped 98
    rw [Spend.keySize, ite_eq_right small, ite_eq_left (Or.inr pair), ite_eq_right (by decide)]
    exact ⟨_, .refl, rfl, ⟨live, lo, hi, checker, sig, code, version⟩,
      fun _ => ⟨rfl, rfl⟩, rfl⟩
  rw [ite_eq_left (decide_eq_true (hybrid.mpr pair)), Spend.keySize, ite_eq_right small,
    ite_eq_right (not_or.mpr ⟨four, pair⟩), ite_eq_left rfl]
  exact ⟨_, .refl, rfl, ⟨live, lo, hi, checker, sig, code, version⟩,
    fun h => (h rfl).elim, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
