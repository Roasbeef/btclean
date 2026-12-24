import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifyWeight
import BtcLean.Impl.ISA.X86.VerifyUnlockResultDelete

/-!
  # The matching checker releases its copied signature

  Use the actual verifier return at +432. The delete request carries
  the original allocation and its full size, including the method byte.

  Checked claims:
  * Both verifier outcomes submit the same sized delete request.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y z req entry back : State}
  {tx : Tx} {i : Nat} {coin : Coin} {ok : Bool}

/-- Both verifier results lead to the same measured delete call. -/
theorem MethodDigest.deleteResult
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (returned : VerifierResult y z ok) (size : hash.length = 20) :
    ∃ req, SignatureDelete signature key ptr address (Core.SequencePool.headers 4) z req := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, allocated, _⟩ := h.decision.entry.reached.path
  have src := h.memory.source.afterVerifier returned.frame
  have code := (src.checker size).2.2.2
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  have bp := returned.kept.2.1.trans h.checker.2.2.2.2.1
  have vec := h.shorter.1
  rw [h.checker.2.2.2.2.2.2.1] at vec
  have gap : DisjointRead 0x27000 1024 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have header := vec.after (fun j hj => returned.frame _ _ (gap.field j 8 hj))
  obtain ⟨_, req, trace, pc, tls, mem, top, kept, arg, count⟩ :=
    Eval.Checker.dispose (f := z.flags) (fs := z.fsBase) code ex returned.site.2 bp
      (readable (by decide)) header.1 (by decide) header.2.2
      (writable (by decide) (by decide)) (writable (by decide) (by decide))
  rw [← returned.site.1] at trace
  have path : CheckedTrace permissions z req := trace
  have del := (src.inputCode size).2
  have exec : UserSpan permissions.executable coreAMD64SizedDeleteBase
      coreAMD64SizedDelete.size := executable (by decide) (by decide +kernel)
  have saved := disposeSaves_status z.mem checkerSP (word signature.length) _ returned.result
  refine ⟨req, allocated.space, path, ⟨pc, pc.symm ▸ Eval.preserve path del exec,
    pc.symm ▸ exec⟩, ⟨arg, count⟩, ⟨top, by rw [top]; decide,
    path.direction.trans returned.thread.2, tls.trans returned.thread.1, kept⟩,
    ⟨by rw [top]; exact readable (by decide), ?_⟩, mem, deleteAt pc,
    VerifyWitness.resume_abi _ _ _⟩
  rw [top, mem]
  exact saved.2

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
