import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignatureCheck

/-!
  # The public key encoding call on RV64

  After returning from CheckSignatureEncoding with one, Core passes
  the second vector, the flag word and a pointer to the signature
  version. CheckPubKeyEncoding reads that version conditionally.

  Checked claims:
  * callKeyEncoding checks entry with both references and the original key.
  * keyEncoding reaches the successful epilogue with the flag word clear.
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

/-- The successful first test passes the second vector and the
original error and signature-version references to the key test. -/
theorem callKeyEncoding
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q) (ok : q 10 = 1) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 494, q, m⟩ (fun t =>
      t.pc = coreRV64CheckPubKeyEncodingBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 508 ∧
      t.regs 10 = array + 24 ∧ t.regs 11 = 0 ∧ t.regs 12 = checkFrame + 20 ∧
      t.regs 13 = 0x4000 ∧ CheckLive array t.regs ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [ok, ite_eq_right (by decide)]
  rv_window mapped ex
  obtain ⟨top, version, flags, sig, pub, guard, err, result, checker⟩ := live
  rw [top]
  exact ⟨_, .refl, rfl, rfl, pub, flags, rfl, err,
    ⟨top, version, flags, sig, pub, guard, err, result, checker⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The second encoding test saves only the guard and the link. -/
def keySpills (m : Memory) (r : Nat → Word) : Memory :=
  store64 (store64 m (checkFrame + -24) 0xc0ffee) (checkFrame + -8) (r 1)

/-- Both flag tests bypass their optional checks and reach the
successful epilogue without inspecting the key's encoding. -/
theorem keyEncoding
    (mapped : Text.Mapped coreRV64CheckPubKeyEncodingBase coreRV64CheckPubKeyEncoding m)
    (ex : TextAccess permissions coreRV64CheckPubKeyEncodingBase
      coreRV64CheckPubKeyEncoding.size)
    (top : r 2 = checkFrame) (flags : r 11 = 0)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64CheckPubKeyEncodingBase, r, m⟩ (fun t =>
      t.pc = coreRV64CheckPubKeyEncodingBase + 72 ∧ t.regs 2 = checkFrame + -32 ∧
      t.regs 16 = 0x6028 ∧ t.regs 10 = 1 ∧
      (∀ j, j ∈ [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → t.regs j = r j) ∧
      t.mem = keySpills m r) := by
  rv_window mapped ex
  erw [cell, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_stores mapped ex as saved with [top]
  rw [flags, ite_eq_left (by decide)]
  rv_window saved ex
  rw [flags]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
