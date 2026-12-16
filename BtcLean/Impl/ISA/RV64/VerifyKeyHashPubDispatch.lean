import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyResume

/-!
  # Dispatch after the RV64 signature hash return

  The loaded vtable contains two distinct methods. The checker compares
  the second one against the linked implementation before calling
  CPubKey::Verify directly with the three local operands.

  Checked claims:
  * The reached method comparison selects the direct call.
  * The key, digest and signature arguments preserve the post-return test.
  * The linked public key verifier and lax DER parser are executable.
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


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {hash signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

open VerifySequenceFixture (imageIndex executable readable writable)
open Tokenizer (Keeps)
open Core.SequencePool (signatureBuffer)

variable {digest : Hash256}

/-- The client loads the checker method and calls the public key
verifier with the three local pointers and the correct return link. -/
theorem checkerVerifyCall
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (obj : r 8 = 0x4800)
    (vt : readLE m 0x4800 8 = coreRV64TransactionCheckerVTableBase + 16)
    (slot : readLE m (coreRV64TransactionCheckerVTableBase + 16 + 48) 8 =
      coreRV64VerifyECDSASignatureBase) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 316, r, m⟩ (fun t =>
      t.pc = coreRV64PubKeyVerifyBase ∧ t.mem = m ∧
      t.regs 1 = coreRV64CheckECDSASignatureBase + 342 ∧
      t.regs 10 = r 22 ∧ t.regs 11 = r 21 ∧ t.regs 12 = r 9 ∧
      ∀ j, j ∉ [1, 10, 11, 12, 14, 15] → t.regs j = r j) := by
  rv_window mapped ex
  rw [obj, vt, slot]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  simp [put_apply, hj]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The key verifier and the DER parser are mapped from their own
linked bytes in the same preserved image. -/
theorem ImageAt.pubKey (h : ImageAt hash m) (size : hash.length = 20) :
    Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m ∧
    TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size ∧
    Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m ∧
    TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size :=
  ⟨h.mapped size (imageIndex coreRV64PubKeyVerifyBase) rfl (by decide),
    executable .pubKeyVerify (by decide),
    h.mapped size (imageIndex coreRV64ParseDerLaxBase) rfl (by decide +kernel),
    executable .parseDerLax (by decide +kernel)⟩

omit supplied in
/-- Read the expected signature check from the three call arguments. -/
def pubKeyTest (s : State) : Bool :=
  Core.Legacy.Readback.resultTest s.mem (s.regs 10) (s.regs 12) (s.regs 11)

/-- The post-hash checker dispatches to the actual key verifier with
the original public key, returned digest and shortened signature. -/
theorem CheckerResumed.dispatch
    (h : CheckerResumed hash signature key ptr address array r q digest s)
    (size : hash.length = 20) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64PubKeyVerifyBase ∧
      t.mem = s.mem ∧ t.regs 1 = coreRV64CheckECDSASignatureBase + 342 ∧
      t.regs 10 = checkedKey ∧ t.regs 11 = hashResult ∧ t.regs 12 = deleteFrame + 8 ∧
      CheckerLive q t.regs ∧ pubKeyTest t = returnedTest s := by
  have image := h.memory.inputs.image
  have code := image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  obtain ⟨vt, _, slot⟩ := image.checker size
  obtain ⟨obj, vec, _, dst, pub⟩ := h.locals
  obtain ⟨t, path, pc, mem, link, a, b, c, same⟩ :=
    checkerVerifyCall code (executable .checkECDSA (by decide +kernel)) obj vt slot
  rw [← h.pc] at path
  refine ⟨t, path, pc, mem, link, a.trans pub, b.trans dst, c.trans vec, ?_, ?_⟩
  · simpa (disch := decide) only [CheckerLive, same] using h.live
  rw [pubKeyTest, returnedTest, mem, a, b, c, dst, h.result]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
