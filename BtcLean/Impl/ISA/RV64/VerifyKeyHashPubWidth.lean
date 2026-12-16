import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubStart

/-!
  # The RV64 SEC1 length argument

  The checker has already validated the shape. The verifier
  recomputes the length from the tag in the copied key and passes
  it to the parser in the fourth argument register.

  Checked claims:
  * The linked comparisons select 33 bytes for tags 2 and 3.
  * Tags 4, 6 and 7 select 65 bytes at the same join.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

/-- Repeating the key shape check supplies the full length of the
original key at the join before the context loads. -/
theorem pubWidth {tag : UInt8} {rest : List UInt8}
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (args : PubArgs r q) (first : q 15 = word tag.toNat) (one : q 10 = 1)
    (good : Spend.HasKeyShape (tag :: rest)) :
    CheckedArrives permissions
      ⟨coreRV64PubKeyVerifyBase + (if tag = 2 ∨ tag = 3 then 174 else 52), q, m⟩
      (fun t => t.pc = coreRV64PubKeyVerifyBase + 100 ∧ PubArgs r t.regs ∧
        t.regs 13 = word (tag :: rest).length ∧ t.mem = m) := by
  rw [Spend.HasKeyShape, Spend.keySize] at good
  by_cases short : tag = 2 ∨ tag = 3
  · rw [ite_eq_left short] at good ⊢
    rv_window mapped ex
    rw [good]
    exact ⟨_, .refl, rfl, args, rfl, rfl⟩
  rw [ite_eq_right short] at good ⊢
  have wide : tag = 4 ∨ tag = 6 ∨ tag = 7 := by
    by_contra invalid
    rw [ite_eq_right invalid, List.length_cons] at good
    omega
  rw [ite_eq_left wide] at good
  obtain ⟨_, plain, hybrid⟩ := tagTests tag
  rv_window mapped ex
  rw [first]
  by_cases four : tag = 4
  · rw [ite_eq_left (beq_iff_eq.mpr (plain.mpr four))]
    rv_block mapped 100
    rw [good]
    exact ⟨_, .refl, rfl, args, rfl, rfl⟩
  rw [ite_eq_right (by simpa only [beq_iff_eq, plain] using four)]
  rv_window mapped ex
  have pair := wide.resolve_left four
  rw [one, first, ite_eq_left (decide_eq_true (Nat.le_of_not_lt (mt hybrid.mp (not_not.mpr pair))))]
  rv_block mapped 100
  rw [good]
  exact ⟨_, .refl, rfl, args, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
