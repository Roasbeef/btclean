import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignatureEncoding

/-!
  # The RV64 signature encoding return

  At the clear-flag success point the pinned routine still checks
  the guard and restores its own 96-byte frame before returning.

  Checked claims:
  * returnSignatureEncoding restores all preserved registers and returns one.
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

/-- The signature encoder's success block checks its guard and
returns the true bit at the original call link without further writes. -/
theorem returnSignatureEncoding
    (mapped : Text.Mapped coreRV64CheckSignatureEncodingBase coreRV64CheckSignatureEncoding m)
    (ex : TextAccess permissions coreRV64CheckSignatureEncodingBase
      coreRV64CheckSignatureEncoding.size)
    (live : EncodingLive r q) (saved : EncodingSaved r m)
    (top : r 2 = checkFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64CheckSignatureEncodingBase + 104, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64CheckSignatureEncodingBase
        coreRV64CheckSignatureEncoding.size) := Need.some.mpr ex
  obtain ⟨stack, cell, gp, tp, s7, s8, s9, s10, s11⟩ := live
  obtain ⟨canary, link, s0, s1, s2, s3, s4, s5, s6⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, cell, canary, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 8 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4, s5, s6]
  exact ⟨rfl, ⟨rfl, top.symm, gp, tp, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, s7, s8, s9, s10, s11⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
