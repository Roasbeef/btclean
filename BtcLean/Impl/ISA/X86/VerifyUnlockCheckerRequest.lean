import BtcLean.Impl.ISA.X86.EvalCheckerSigRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerProtected

/-!
  # The x86-64 checker's measured signature allocation

  The first stack vector supplies the actual byte count. The service
  answers only the linked allocator call at the signature-copy site
  with a positive count within the Script item limit.

  Checked claims:
  * The linked request writes its length, header and return address.
  * The reply restores the link and supplies a fresh allocation.
  * Both vectors, the active script and the caller remain represented.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

/-- This allocator accepts only the signature copy's nonempty, bounded
request and returns the fifth slot without changing any bytes. -/
def checkerNew (s : State) : Option State :=
  if s.pc = coreAMD64OperatorNewBase ∧ readLE s.mem (s.regs 4) 8 =
      coreAMD64CheckECDSASignatureBase + 229 ∧
      0 < (s.regs 7).toNat ∧ (s.regs 7).toNat ≤ 520 then
    some (VerifyWitness.resume s (payload 4))
  else none

/-- The measured signature length and the allocator link remain
readable after the local vector's initialization. -/
theorem requestFields (m : Memory) (n : Nat) :
    let out := requestSaves m checkerSP n
    readLE out (checkerSP - 8) 8 = coreAMD64CheckECDSASignatureBase + 229 ∧
    readLE out (checkerSP + 8) 8 = word n ∧
    Scan.Framed m out (checkerSP - 8) 48 := by
  refine ⟨Scan.read_eight .., ?_, ?_⟩
  · simp (disch := first | apply separate <;> decide | fail) only
      [requestSaves, DisjointRead.read_store, Scan.read_eight]
  unfold requestSaves
  intro a k away
  have low : DisjointRead (checkerSP - 8) 8 a k := away.storeField 0 8 (by decide)
  have tail : DisjointRead checkerSP 40 a k := away.storeField 8 40 (by decide)
  erw [low.read_store, (tail.storeField 24 8 (by decide)).read_store,
    (tail.storeField 16 8 (by decide)).read_store, (tail.storeField 8 8 (by decide)).read_store,
    (tail.storeField 32 8 (by decide)).read_store]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker has allocated the exact count loaded from the signature
vector and has returned to the instruction following its request. -/
structure SignatureAllocated (hash signature key : List UInt8) (ptr address array : Word)
    (z request alloc : State) : Prop where
  /-- The linked caller reaches operator new. -/
  path : CheckedTrace permissions z request
  /-- The allocator is the mapped and executable linked target. -/
  text : request.pc = coreAMD64OperatorNewBase ∧
    Mapped request.pc coreAMD64OperatorNew request.mem ∧
    UserSpan permissions.executable request.pc coreAMD64OperatorNew.size
  /-- The request has the exact size, alignment, link and clear DF. -/
  call : request.regs 7 = word signature.length ∧ request.regs 4 = checkerSP - 8 ∧
    (request.regs 4).toNat % 16 = 8 ∧ request.directionFlag = false ∧
    UserSpan permissions.readable (request.regs 4) 8 ∧
    readLE request.mem (request.regs 4) 8 = coreAMD64CheckECDSASignatureBase + 229
  /-- The selected service really answered this request. -/
  reply : checkerNew request = some alloc ∧ GetOp.Resumes (fun _ => True) request alloc
  /-- The retained bytes exclude the entire new allocation. -/
  space : StackCopy.DataAllocation (survivors signature key ptr address array)
    permissions (payload 4) signature.length
  /-- The response returns through the reloaded link with the correct pointer. -/
  returned : alloc.pc = coreAMD64CheckECDSASignatureBase + 229 ∧ alloc.regs 0 = payload 4 ∧
    alloc.directionFlag = false ∧ alloc.fsBase = 0x6000 ∧ alloc.regs 4 = checkerSP ∧
    alloc.regs 5 = checkerSP + 208
  /-- The input and checker registers retain their values. -/
  args : alloc.regs 12 = array ∧ alloc.regs 3 = 0x4800 ∧ alloc.regs 14 = scriptCode ∧
    alloc.regs 13 = 0 ∧ alloc.regs 15 = checkerSP + 80
  /-- Only the local initialization and link writes changed memory. -/
  frame : Scan.Framed z.mem alloc.mem (checkerSP - 8) 48
  /-- The continuation can reload the original signature length. -/
  len : readLE alloc.mem (checkerSP + 8) 8 = word signature.length
  /-- Both original vectors and the prepared script remain readable. -/
  memory : CheckerData hash signature key array ptr address alloc.mem

/-- Every copied key with the original two vector slots leads to
the exact allocation response for the full signature length. -/
theorem CopiedKey.allocate (h : CopiedKey hash signature key ptr address array v u entry z)
    (earlier : Earlier live [(ptr, signature), (address, key)]) (slots : array = headers 4)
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
  have abi := VerifyWitness.resume_abi (fun _ => True) req (payload 4)
  have child : Scan.Framed z.mem req.mem findScratch 288 :=
    fun a n away => keep a n (away.storeField 56 48 (by decide))
  refine ⟨req, VerifyWitness.resume req (payload 4), step,
    ⟨pc, pc.symm ▸ Eval.preserve step loaded exec, pc.symm ▸ exec⟩,
    ⟨len, rsp, by rw [rsp]; decide, step.direction.trans direction,
      by rw [rsp]; exact readable (by decide), link⟩,
    ⟨ite_eq_left ⟨pc, link, by omega, by omega⟩, abi⟩, copySpace earlier slots bound,
    ⟨abi.1.trans link, rfl, (VerifyWitness.resume_direction _ _).1, seg.trans fs,
      by rw [abi.2.1, rsp, BitVec.sub_add_cancel], (saved 5 (by decide)).trans bp⟩,
    ⟨(saved 12 (by decide)).trans vec, (saved 3 (by decide)).trans obj,
      (saved 14 (by decide)).trans script, (saved 13 (by decide)).trans version,
      (saved 15 (by decide)).trans localKey⟩, keep, spill, h.memory.child child size bound⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
