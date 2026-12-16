import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubStart

/-!
  # The RV64 public key verifier return

  The failure instruction clears the result before the common
  return path. The common suffix checks the guard, restores six
  spilled registers and jumps to the original link.

  Checked claims:
  * Both paths restore the stack and all caller-preserved registers.
  * The ordinary suffix passes the original result through unchanged.
  * At the failure entry the verifier returns zero.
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

/-- The common return path preserves the result register and
restores the verifier's caller through its original link. -/
theorem pubReturn
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (live : PubLive r q) (saved : PubSaved r m)
    (top : r 2 = deleteFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64PubKeyVerifyBase + 70, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = q 10 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size) :=
    Need.some.mpr ex
  obtain ⟨stack, cell, gp, tp, s5, s6, s7, s8, s9, s10, s11⟩ := live
  obtain ⟨link, s0, s1, s2, s3, s4, canary⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, cell, canary, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 6 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4]
  exact ⟨rfl, ⟨rfl, top.symm, gp, tp, rfl, rfl, rfl, rfl, rfl,
    s5, s6, s7, s8, s9, s10, s11⟩, trivial⟩

/-- Entering the failure block clears the result before taking the
same checked return to the original checker. -/
theorem pubFalse
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (live : PubLive r q) (saved : PubSaved r m)
    (top : r 2 = deleteFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64PubKeyVerifyBase + 68, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size) :=
    Need.some.mpr ex
  change RunToRetC (some permissions) _ _
  rv_block mapped 70
  exact pubReturn (q := put q 10 0) mapped ex live saved top even guard

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
