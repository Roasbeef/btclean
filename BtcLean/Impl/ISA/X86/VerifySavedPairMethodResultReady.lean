import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResultRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockTrueReady

/-!
  # Resuming the true result allocation

  The supplied allocator returns through the link on the caller’s
  stack. The next instruction installs the returned pointer.

  Checked claims:
  * The linked interpreter resumes with the one-byte destination.
  * The allocation preserves live reads outside the call link.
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

/-- The checked return move places the result pointer in RCX and leaves
the caller ready to install a one-byte item. -/
structure ResultReady (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u z done t alloc : State) : Prop where
  /-- Both the allocation and the return move use this caller and reply. -/
  via : ∃ req,
    ResultRequest flags hash signature key ptr address array origin target u z done t req ∧
    (VerifyWitness.resume req (poolPayload 2)).pc = coreAMD64EvalScriptBase + 13923 ∧
    CheckedTrace permissions (VerifyWitness.resume req (poolPayload 2)) alloc
  /-- The first slot is ready to be filled. -/
  pc : alloc.pc = coreAMD64EvalScriptBase + 13926
  /-- The interpreter's frame and script registers survive. -/
  regs : Eval.Live sp (registers 6) alloc.regs
  /-- The segment base is unchanged. -/
  tls : alloc.fsBase = 0x6000
  /-- Both the static source and the allocated byte are in place. -/
  args : alloc.regs 3 = array ∧ alloc.regs 13 = coreAMD64TrueVector ∧
    alloc.regs 1 = poolPayload 2 ∧ alloc.regs 15 = 1
  /-- The first slot and link are the only writes. -/
  mem : alloc.mem = storeLE 8 (StackCopy.cleared t.mem array) (sp - 8)
    (coreAMD64EvalScriptBase + 13923)
  /-- The interpreter's image is still mapped. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript alloc.mem

/-- The service consumes the actual pushed link and the checked
instruction transfers its return register to the destination register. -/
theorem ResultRequest.receive
    (h : ResultRequest flags hash signature key ptr address array origin target u z done t req) :
    ∃ alloc,
      ResultReady flags hash signature key ptr address array origin target u z done t alloc := by
  have abi := h.reply.2
  have before := abi.1.trans h.link.2.2.2.2.1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  obtain ⟨_, alloc, path, loc, mem, tls, dst, rsp, same⟩ :=
    pickupTrue (s := VerifyWitness.resume req (poolPayload 2)) h.code before ex
  have saved (i) (hi : i ∈ [3, 5, 12, 13, 14, 15]) :=
    (same i hi).trans (abi.2.2.2.1 i hi)
  refine ⟨alloc, ⟨req, h, before, path⟩, loc, ⟨?_, (saved 5 (by decide)).trans h.regs.1,
    (saved 12 (by decide)).trans h.regs.2.1⟩, tls.trans (abi.2.2.1.trans h.regs.2.2),
    ⟨(saved 3 (by decide)).trans h.saved.1, (saved 13 (by decide)).trans h.saved.2.1,
      dst, (saved 15 (by decide)).trans h.saved.2.2⟩,
    mem.trans h.mem, Eval.preserve path h.code ex⟩
  rw [rsp, abi.2.1, h.link.1]
  rfl

/-- All live reads outside the pushed return link agree with the
state just after the two operand releases. -/
theorem ResultReady.keep
    (h : ResultReady flags hash signature key ptr address array origin target u z done t alloc)
    {a : Word} {k : Nat} (span : Span live a k) (lo : DisjointRead (sp - 8) 8 a k) :
    readLE alloc.mem a k = readLE t.mem a k := by
  obtain ⟨_, call, _⟩ := h.via
  have slot : DisjointRead array 24 a k := by
    simpa using (call.inputs.start.stack.apart span).flip.storeField 0 24 (by decide)
  rw [h.mem, lo.read_store, clearedFrame _ _ _ _ slot]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
