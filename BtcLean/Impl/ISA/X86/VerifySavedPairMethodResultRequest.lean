import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedInputs
import BtcLean.Impl.ISA.X86.VerifyUnlockTrueRequest

/-!
  # Requesting a byte for the true result

  The requested byte reuses the allocation released by the earlier
  comparison. Both original operands have already been released.

  Checked claims:
  * The interpreter reaches the mapped one-byte allocation call.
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

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req : State}

/-- The allocator request is connected to the two operand releases.
The previous comparison released the same byte before the checker ran. -/
structure ResultRequest (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u z done t req : State) : Prop where
  /-- The caller released both stack inputs after a successful check. -/
  inputs : VerifiedInputs flags hash signature key ptr address array origin target u z done t true
  /-- The checked trace enters the allocator. -/
  path : CheckedTrace permissions t req
  /-- The instruction pointer names the linked allocator. -/
  pc : req.pc = coreAMD64OperatorNewBase
  /-- The allocator is mapped and executable. -/
  loaded : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew req.mem ∧
    UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size
  /-- The interpreter remains mapped at the call. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript req.mem
  /-- The saved return address, stack and direction flag satisfy the ABI. -/
  link : LibraryEntry req (coreAMD64EvalScriptBase + 13923)
  /-- The allocation argument is exactly one. -/
  size : req.regs 7 = 1
  /-- The selected source, length and destination stay in saved registers. -/
  saved : req.regs 3 = array ∧ req.regs 13 = coreAMD64TrueVector ∧ req.regs 15 = 1
  /-- The interpreter's base, script register and thread segment survive. -/
  regs : req.regs 5 = sp + 1840 ∧ req.regs 12 = registers 6 ∧ req.fsBase = 0x6000
  /-- The trace clears one spare slot and writes the return address. -/
  mem : req.mem = storeLE 8 (StackCopy.cleared t.mem array) (sp - 8)
    (coreAMD64EvalScriptBase + 13923)
  /-- The actual result fits outside the other allocations and live frame. -/
  space : DataAllocation (releaseLive array [(ptr, signature), (address, key)])
    permissions (poolPayload 2) 1
  /-- The concrete policy answers this call at the released address. -/
  reply : respond req = some (VerifyWitness.resume req (poolPayload 2)) ∧
    GetOp.Resumes live req (VerifyWitness.resume req (poolPayload 2))

/-- After the two input releases the measured true arm enters the
allocator with a one-byte request at its own saved link. -/
theorem VerifiedInputs.requestTrue
    (h : VerifiedInputs flags hash signature key ptr address array origin target u z done t true)
    (size : hash.length = 20) :
    ∃ req,
      ResultRequest flags hash signature key ptr address array origin target u z done t req := by
  obtain ⟨_, _, two⟩ := h.via
  have src := h.start.source.after h.reads.1
  have image := (src.inputCode size).1
  have truth := (src.globals size).1.1.1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have head := (h.reads.2 160 8 (by decide)).trans h.start.main
  have bit := (h.reads.2 178 1 (by decide)).trans h.start.result.2
  have space : UserSpan permissions.writable array 24 := by
    simpa [UserSpan] using h.start.stack.storage.2.2.2.1.field 0 24 (by decide)
  obtain ⟨_, req, trace, loc, seg, top, bp, script, dst, source, one, len, mem⟩ :=
    startTrue image two.pc ex two.regs.2.1 two.stack head h.head (by simp) bit truth
      (readable (by decide)) (readable (by decide)) (readable (by decide)) space
      (by rw [two.regs.1]; exact writable (by decide) (by decide))
  rw [two.regs.1] at top mem
  have exec : UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size :=
    executable (by decide) (by decide +kernel)
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have loaded := src.loaded (code := coreAMD64OperatorNew)
    (Segment.mappedWith (i := imageIndex coreAMD64OperatorNewBase) ok rfl) exec
    (held (by decide +kernel)) (by decide)
  have slot : readLE req.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 13923 := by
    rw [mem]
    exact Btcd.RiscV.readLE_store64 _ _ _
  exact ⟨req, h, trace, loc, ⟨Eval.preserve trace loaded exec, exec⟩, Eval.preserve trace image ex,
    libraryEntry top (trace.direction.trans two.direction) slot (by decide), one,
    ⟨dst, source, len⟩, ⟨bp, script.trans two.regs.2.2, seg.trans two.tls⟩, mem,
    h.start.resultSpace, checkSigAt loc top slot one, VerifyWitness.resume_abi ..⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
