import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerPrepare

/-!
  # The one-byte RV64 signature copy

  A signature consisting solely of the hash mode still takes a real
  load and store. It reaches the same vector update as the longer
  memmove path.

  Checked claims:
  * The one-byte path copies exactly the source byte without a library call.
  * A longer signature reaches the move stub with the original vector bounds.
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

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)

/-- The one-byte case copies the hash mode directly and rejoins the
signature header update with all saved arguments intact. -/
theorem checkerSingleByte
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : SignatureLive r q 1) (dest : q 10 = signatureBuffer) (src : q 11 = ptr)
    (len : q 12 = word 1) (one : q 15 = 1) (read : Span permissions.readable ptr 1)
    (gap : DisjointRead signatureBuffer 1 ptr 1) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 460, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + 260 ∧ SignatureLive r t.regs 1 ∧
      Core.Copy.Prefix m t.mem ptr signatureBuffer 1 1) := by
  rv_window mapped ex
  rw [len, one, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [src]
  refine ⟨⟨Nat.mod_one _, read⟩, ?_⟩
  rv_stores mapped ex as saved with [dest]
  refine ⟨_, .refl, rfl, held, ?_⟩
  simpa [word] using
    (Core.Copy.start (m := m)).advance gap (by decide) (by decide)

/-- The multi-byte branch calls the linked transfer stub with the
original pointer and the complete byte count, including the hash mode. -/
theorem checkerMoveCall
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : SignatureLive r q n) (dest : q 10 = signatureBuffer) (src : q 11 = ptr)
    (len : q 12 = word n) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 252, q, m⟩ (fun t =>
      t.pc = coreRV64MemmovePLTBase ∧ t.regs 1 = coreRV64CheckECDSASignatureBase + 260 ∧
      t.regs 10 = signatureBuffer ∧ t.regs 11 = ptr ∧ t.regs 12 = word n ∧
      SignatureLive r t.regs n ∧ t.mem = m) := by
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, dest, src, len, held, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
