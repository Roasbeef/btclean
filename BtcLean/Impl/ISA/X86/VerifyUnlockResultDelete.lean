import BtcLean.Impl.ISA.X86.VerifyUnlockSecpReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeSaved
import BtcLean.Impl.ISA.X86.EvalCheckerSavedResult

/-!
  # The x86-64 sized delete following signature verification

  The request retains the original allocation size and stores the
  actual verifier register as a single byte. A concrete service
  response preserves the byte, the caller's frame and the real link.

  Checked claims:
  * The original allocation and capacity reach the pinned delete entry.
  * The linked checker resumes with the verifier byte in its local slot.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u entry z back t d y q req : State} {ok : Bool}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- The checked call submits the original allocation for deletion,
including its method byte in the requested size. -/
structure SignatureDelete (signature key : List UInt8) (ptr address array : Word)
    (z req : State) : Prop where
  /-- The original allocated bytes are separate from all surviving operands. -/
  space : StackCopy.DataAllocation (survivors signature key ptr address array)
    permissions (payload 4) signature.length
  /-- The verifier's return state starts the checked call. -/
  path : CheckedTrace permissions z req
  /-- The reached sized-delete image is present and executable. -/
  text : req.pc = coreAMD64SizedDeleteBase ∧ Mapped req.pc coreAMD64SizedDelete req.mem ∧
    UserSpan permissions.executable req.pc coreAMD64SizedDelete.size
  /-- The caller passes the allocated pointer and its full capacity. -/
  args : req.regs 7 = payload 4 ∧ req.regs 6 = word signature.length
  /-- The stack, thread base and nonvolatile frame pointer have the original values. -/
  frame : req.regs 4 = checkerSP - 8 ∧ (req.regs 4).toNat % 16 = 8 ∧
    req.directionFlag = false ∧ req.fsBase = 0x6000 ∧ req.regs 5 = checkerSP + 208
  /-- The delete response returns through the actual user link. -/
  link : UserSpan permissions.readable (req.regs 4) 8 ∧
    readLE req.mem (req.regs 4) 8 = coreAMD64CheckECDSASignatureBase + 519
  /-- The three stores are those made with the actual return register. -/
  stores : req.mem = disposeSaves z.mem checkerSP (word signature.length) (z.regs 0)
  /-- The fixture's service accepts this exact state and preserves caller memory. -/
  service : respond req = some (VerifyWitness.resume req 0) ∧
    GetOp.Resumes (fun _ => True) req (VerifyWitness.resume req 0)

/-- Both verifier results lead to the same measured delete call. -/
theorem LegacyHashReturn.deleteResult
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (returned : VerifierResult y z ok) (size : hash.length = 20) :
    ∃ req, SignatureDelete signature key ptr address array z req := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, allocated, _, _, _⟩ := h.decision.entry.reached.path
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

/-- The actual delete reply resumes at the saved checker link with
the saved Boolean intact and only the three local stores visible. -/
theorem SignatureDelete.returns (h : SignatureDelete signature key ptr address array z req)
    (returned : VerifierResult y z ok) :
    let q := VerifyWitness.resume req 0
    q.pc = coreAMD64CheckECDSASignatureBase + 519 ∧ q.regs 4 = checkerSP ∧
    q.regs 5 = checkerSP + 208 ∧ q.fsBase = 0x6000 ∧ q.directionFlag = false ∧
    readLE q.mem (checkerSP + 7) 1 = (if ok then 1 else 0) ∧
    Scan.Framed z.mem q.mem (checkerSP - 8) 24 := by
  have abi := h.service.2
  obtain ⟨top, _, _, fs, bp⟩ := h.frame
  refine ⟨abi.1.trans h.link.2, ?_, (abi.2.2.2.1 5 (by decide)).trans bp,
    fs, (VerifyWitness.resume_direction ..).1, ?_, ?_⟩
  · rw [abi.2.1, top]
    rfl
  · change readLE req.mem _ _ = _
    rw [h.stores]
    exact (disposeSaves_status _ _ _ _ returned.result).1
  change Scan.Framed z.mem req.mem _ _
  rw [h.stores]
  exact disposeSaves_frame _ _ _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
