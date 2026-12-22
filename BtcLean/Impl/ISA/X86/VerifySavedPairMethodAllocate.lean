import BtcLean.Impl.ISA.X86.VerifySavedPairMethodCopy
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerRequest

/-!
  # The signature vector allocation after the flagged key copy

  The first vector still points to the original signature. The measured
  length determines the allocation size and the return link identifies
  the linked call site before the checker removes the hash type.

  Checked claims:
  * The allocator receives the full length including the hash type.
  * The reply reaches +229 with the original vectors and copied key intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {entry z : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every copied key with the original two vector slots leads to
the exact allocation response for the full signature length. -/
theorem MethodCopy.allocate (h : MethodCopy hash signature key ptr address array entry z)
    (earlier : Earlier live [(ptr, signature), (address, key)])
    (slots : array = Core.SequencePool.headers 4)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ request alloc, SignatureAllocated hash signature key ptr address array z request alloc := by
  obtain ⟨bp, top, fs, direction⟩ := h.frame
  obtain ⟨vec, obj, script, version, localKey⟩ := h.args
  have pos : 0 < signature.length := h.memory.stack.storage.2.1.1
  have header := h.memory.stack.storage.1.head
  have read : UserSpan permissions.readable (z.regs 12) 16 := by
    rw [vec, slots]
    exact readable (by decide)
  have count : readLE z.mem (z.regs 12 + 8) 8 - readLE z.mem (z.regs 12) 8 =
      word signature.length := by
    rw [vec, header.1.1, header.1.2.1, BitVec.add_comm, BitVec.add_sub_cancel]
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, req, path, pc, seg, mem, rsp, len, saved⟩ := signatureRequest
    (f := z.flags) (fs := z.fsBase) (h.memory.source.checker size).2.2.2 ex top bp
    (by decide) read count pos bound (readable (by decide)) (writable (by decide) (by decide))
    (writable (by decide) (by decide))
  rw [← h.pc] at path
  have step : CheckedTrace permissions z req := path
  have exec : UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size :=
    executable (by decide) (by decide +kernel)
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have loaded := h.memory.source.loaded (code := coreAMD64OperatorNew)
    (Segment.mappedWith (i := imageIndex coreAMD64OperatorNewBase) ok rfl) exec
    (held (by decide +kernel)) (by decide)
  obtain ⟨ret, spill, keep⟩ := requestFields z.mem signature.length
  rw [← mem] at ret spill keep
  have link : readLE req.mem (req.regs 4) 8 = coreAMD64CheckECDSASignatureBase + 229 := by
    rw [rsp, ret]
  have amount : (req.regs 7).toNat = signature.length := by
    rw [len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have abi := VerifyWitness.resume_abi (fun _ => True) req (Core.SequencePool.payload 4)
  have child : Scan.Framed z.mem req.mem findScratch 288 :=
    fun a n away => keep a n (away.storeField 56 48 (by decide))
  refine ⟨req, VerifyWitness.resume req (Core.SequencePool.payload 4), step,
    ⟨pc, pc.symm ▸ Eval.preserve step loaded exec, pc.symm ▸ exec⟩,
    ⟨len, rsp, by rw [rsp]; decide, step.direction.trans direction,
      by rw [rsp]; exact readable (by decide), link⟩,
    ⟨ite_eq_left ⟨pc, link, by omega, by omega⟩, abi⟩, copySpace earlier slots bound,
    ⟨abi.1.trans link, rfl, (VerifyWitness.resume_direction _ _).1, seg.trans fs,
      by rw [abi.2.1, rsp, BitVec.sub_add_cancel], (saved 5 (by decide)).trans bp⟩,
    ⟨(saved 12 (by decide)).trans vec, (saved 3 (by decide)).trans obj,
      (saved 14 (by decide)).trans script, (saved 13 (by decide)).trans version,
      (saved 15 (by decide)).trans localKey⟩, keep, spill, h.memory.child child size bound⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
