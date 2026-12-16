import BtcLean.Impl.ISA.X86.VerifyUnlockTrueRequest
import BtcLean.Impl.ISA.X86.EvalCheckerReceiveTrue

/-!
  # The successful x86-64 CHECKSIG allocation returns its byte

  The interpreter returns to its own link and receives the pointer
  before the common three header stores.

  Checked claims:
  * The concrete policy returns the exact available byte for CHECKSIG.
  * Only the spare header and saved link can change before initialization.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The checked return move places the result pointer in RCX and leaves
the caller ready to install a one-byte item. -/
structure TrueReady (hash signature key : List UInt8) (ptr address array : Word)
    (v u done t alloc : State) (copy : CheckerCopy)
    (deep : Bool := false) : Prop where
  /-- Both the allocation and the return move use this caller and reply. -/
  via : ∃ req, TrueRequest hash signature key ptr address array v u done t req copy deep ∧
    (VerifyWitness.resume req (payload 2)).pc = coreAMD64EvalScriptBase + 13923 ∧
    CheckedTrace permissions (VerifyWitness.resume req (payload 2)) alloc
  /-- The first slot is ready to be filled. -/
  pc : alloc.pc = coreAMD64EvalScriptBase + 13926
  /-- The interpreter's frame and script registers survive. -/
  regs : Eval.Live sp (registers 6) alloc.regs
  /-- The segment base is unchanged. -/
  tls : alloc.fsBase = 0x6000
  /-- Both the static source and the allocated byte are in place. -/
  args : alloc.regs 3 = array ∧ alloc.regs 13 = coreAMD64TrueVector ∧
    alloc.regs 1 = payload 2 ∧ alloc.regs 15 = 1
  /-- The first slot and link are the only writes. -/
  mem : alloc.mem = storeLE 8 (StackCopy.cleared t.mem array) (sp - 8)
    (coreAMD64EvalScriptBase + 13923)
  /-- The interpreter's image is still mapped. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript alloc.mem

/-- The service consumes the actual pushed link and the checked
instruction transfers its return register to the destination register. -/
theorem TrueRequest.receive
    (h : TrueRequest hash signature key ptr address array v u done t req copy deep) :
    ∃ alloc, TrueReady hash signature key ptr address array v u done t alloc copy deep := by
  have abi := h.reply.2
  have before := abi.1.trans h.link.2.2.2.2.1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  obtain ⟨_, alloc, path, loc, mem, tls, dst, rsp, same⟩ :=
    pickupTrue (s := VerifyWitness.resume req (payload 2)) h.code before ex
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
theorem TrueReady.keep
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep)
    {a : Word} {k : Nat} (span : Span live a k) (lo : DisjointRead (sp - 8) 8 a k) :
    readLE alloc.mem a k = readLE t.mem a k := by
  obtain ⟨_, call, _⟩ := h.via
  have slot : DisjointRead array 24 a k := by
    simpa using (call.inputs.start.stack.apart span).flip.storeField 0 24 (by decide)
  rw [h.mem, lo.read_store, clearedFrame _ _ _ _ slot]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
