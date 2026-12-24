import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockParserFailure
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReads
import BtcLean.Impl.ISA.X86.EvalCheckerDisposed

/-!
  # Releasing the signature copy on the returned verifier path

  The checker uses the allocation's full capacity even if the
  signature had only a method byte. Its responder is the existing
  pool deletion service. Neither parser predicts that response.

  Checked claims:
  * The mapped sized-delete call uses the original fresh allocation.
  * The actual response resumes with the saved Boolean and frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u entry z back t d y q : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- The concrete checked call releases the same allocation with the
original byte count and retains the protected caller after return. -/
structure ReleasedCopy (signature key : List UInt8) (ptr address array : Word)
    (z q : State) : Prop where
  /-- The full capacity is fresh with respect to the surviving operands. -/
  space : StackCopy.DataAllocation (survivors signature key ptr address array)
    permissions (payload 4) signature.length
  /-- The reached delete has the mapped callee, measured allocation,
  aligned stack, saved response link and forward direction. -/
  via : ∃ req, CheckedTrace permissions z req ∧ req.pc = coreAMD64SizedDeleteBase ∧
    Mapped req.pc coreAMD64SizedDelete req.mem ∧
    UserSpan permissions.executable req.pc coreAMD64SizedDelete.size ∧
    req.regs 7 = payload 4 ∧ req.regs 6 = word signature.length ∧
    req.regs 4 = checkerSP - 8 ∧ (req.regs 4).toNat % 16 = 8 ∧
    req.directionFlag = false ∧ UserSpan permissions.readable (req.regs 4) 8 ∧
    readLE req.mem (req.regs 4) 8 = coreAMD64CheckECDSASignatureBase + 519 ∧
    respond req = some q ∧ GetOp.Resumes (fun _ => True) req q
  /-- The service resumes in the checker with its frame intact. -/
  returned : q.pc = coreAMD64CheckECDSASignatureBase + 519 ∧
    q.regs 4 = checkerSP ∧ q.regs 5 = checkerSP + 208 ∧
    q.fsBase = 0x6000 ∧ q.directionFlag = false
  /-- The saved byte records the same false result after the reply. -/
  failed : readLE q.mem (checkerSP + 7) 1 = 0
  /-- Only the local count, saved byte and link may change. -/
  frame : Scan.Framed z.mem q.mem (checkerSP - 8) 24

/-- A zero verifier result with the original shortened vector reaches
the same sized delete regardless of which parser failed. -/
theorem LegacyHashReturn.dispose
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y)
    (failed : VerifyFailed y z) (size : hash.length = 20) :
    ∃ q, ReleasedCopy signature key ptr address array z q := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, allocated, _, _, _⟩ := h.decision.entry.reached.path
  have src := h.memory.source.afterVerifier failed.frame
  have code := (src.checker size).2.2.2
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  have bp := failed.kept.2.1.trans h.checker.2.2.2.2.1
  have vec := h.shorter.1
  rw [h.checker.2.2.2.2.2.2.1] at vec
  have gap : DisjointRead 0x27000 1024 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have header := vec.after (fun j hj => failed.frame _ _ (gap.field j 8 hj))
  obtain ⟨_, req, trace, pc, tls, mem, top, kept, arg, count⟩ :=
    Eval.Checker.dispose (f := z.flags) (fs := z.fsBase) code ex failed.site.2 bp
      (readable (by decide)) header.1 (by decide) header.2.2
      (writable (by decide) (by decide)) (writable (by decide) (by decide))
  rw [← failed.site.1] at trace
  have path : CheckedTrace permissions z req := trace
  have del := (src.inputCode size).2
  have exec : UserSpan permissions.executable coreAMD64SizedDeleteBase
      coreAMD64SizedDelete.size := executable (by decide) (by decide +kernel)
  rw [failed.result] at mem
  have abi := VerifyWitness.resume_abi (fun _ => True) req 0
  have saved := disposeSaves_result z.mem checkerSP (word signature.length)
  have link : readLE req.mem (req.regs 4) 8 = coreAMD64CheckECDSASignatureBase + 519 :=
    by rw [top, mem]; exact saved.2
  refine ⟨VerifyWitness.resume req 0, allocated.space, ⟨req, path, pc,
    pc.symm ▸ Eval.preserve path del exec, pc.symm ▸ exec, arg, count, top,
    by rw [top]; decide, path.direction.trans failed.thread.2,
    by rw [top]; exact readable (by decide), link, deleteAt pc, abi⟩,
    ⟨abi.1.trans link, ?_, (abi.2.2.2.1 5 (by decide)).trans kept,
      tls.trans failed.thread.1, (VerifyWitness.resume_direction ..).1⟩,
    ?_, ?_⟩
  · rw [abi.2.1, top]
    rfl
  · change readLE req.mem _ _ = 0
    rw [mem]
    exact saved.1
  change Scan.Framed z.mem req.mem _ _
  rw [mem]
  exact disposeSaves_frame _ _ _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
