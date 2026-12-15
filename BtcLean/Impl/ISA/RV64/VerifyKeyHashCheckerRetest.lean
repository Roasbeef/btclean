import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerCopied

/-!
  # The RV64 checker tests the copied key tag

  The post-copy test reads the local byte. Its first branch accepts
  tags two through four. The second accepts six and seven.

  Checked claims:
  * A key admitted before the copy passes the second tag test.
  * The tests preserve all checker arguments and leave memory unchanged.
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
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

/-- The post-copy tests at the original return address accept all
five tags of well-sized keys and reach the signature vector loads. -/
theorem checkerRetest {tag : UInt8} {rest : List UInt8}
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : CheckerHeld r q)
    (copy : Core.ScriptRange m checkedKey (checkedKey + word (tag :: rest).length)
      (tag :: rest)) (good : Spend.HasKeyShape (tag :: rest)) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 162, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + 192 ∧ CheckerHeld r t.regs ∧ t.mem = m) := by
  have tags : (tag = 2 ∨ tag = 3 ∨ tag = 4) ∨ tag = 6 ∨ tag = 7 := by
    rw [Spend.HasKeyShape, Spend.keySize] at good
    split_ifs at good <;> simp_all only [List.length_cons] <;> tauto
  rv_window mapped ex
  rw [held.1.1]
  refine ⟨access (by decide), ?_⟩
  erw [copy.opcode]
  rcases tags with short | hybrid
  · have small : (((word tag.toNat + -2).truncate 32).signExtend 64 &&& 255).toNat ≤
        (2 : Word).toNat := by
      rcases short with rfl | rfl | rfl <;> decide
    rw [ite_eq_left (decide_eq_true small)]
    exact ⟨_, .refl, rfl, held, rfl⟩
  have long : ¬ (((word tag.toNat + -2).truncate 32).signExtend 64 &&& 255).toNat ≤
      (2 : Word).toNat := by
    rcases hybrid with rfl | rfl <;> decide
  rw [ite_eq_right (by simpa only [decide_eq_true_eq] using long)]
  rv_window mapped ex
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, (tagTests tag).2.2, not_not] using hybrid)]
  exact ⟨_, .refl, rfl, held, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
