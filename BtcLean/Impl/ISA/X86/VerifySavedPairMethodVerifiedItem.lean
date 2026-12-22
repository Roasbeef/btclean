import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResultFrame
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedControl
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerDepth

/-!
  # A single occupied result slot after either verifier byte

  The interpreter uses a null item for false and a one-byte item
  for true. Both paths rejoin at the same depth test.

  Checked claims:
  * The real checker byte selects the sole remaining item.
  * Both publications reach the final instruction with balanced conditionals.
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

/-- A true result owns the single byte one. A false result uses a
null vector in the same first slot. -/
def VerifiedTop (array : Word) (m : Memory) (ok : Bool) : Prop :=
  if ok then MainStack permissions live m sp array 4 [(poolPayload 2, [1])]
  else Core.Output.Header m array 0 0 0

/-- The verifier result selects the checked publication path. Both
branches restore the interpreter and its original caller. -/
structure VerifiedItem (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u z done next : State) (ok : Bool) : Prop where
  /-- The true arm enters the allocator. The false arm uses no payload. -/
  via : if ok then ∃ t alloc,
      ResultReady flags hash signature key ptr address array origin target u z done t alloc ∧
      CheckedTrace permissions alloc next ∧
      next.mem = putTrue alloc.mem array (poolPayload 2) (sp + 1984#64)
    else ∃ t,
      VerifiedInputs flags hash signature key ptr address array origin target u z done t false ∧
      CheckedTrace permissions t next ∧ next.mem = falseMemory t.mem array
  /-- The interpreter is about to increment the final ordinal. -/
  pc : next.pc = coreAMD64EvalScriptBase + 723
  /-- The thread segment remains unchanged. -/
  tls : next.fsBase = 0x6000
  /-- The frame and script registers retain their original values. -/
  regs : Eval.Live sp (registers 6) next.regs
  /-- Exactly one of the four allocated slots is occupied. -/
  head : Core.Output.Header next.mem (sp + 1984#64) array (array + 24) (array + 96#64)
  /-- The item is the Boolean returned by the actual checker. -/
  item : VerifiedTop array next.mem ok
  /-- All four slots remain allocated. -/
  slots : DataAllocation live permissions array 96
  /-- The interpreter reached its last opcode with balanced conditionals. -/
  control : FalseControl next.mem
  /-- The locking script and loader images are still present. -/
  source : Source hash next.mem true
  /-- The original verifier and conditional backup are live. -/
  caller : Original flags signature key origin next.mem

/-- The linked interpreter consumes both operands, publishes the actual
result and passes its depth check for either verifier outcome. -/
theorem VerifiedExit.publish
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok)
    (equal : EqualAt hash (Core.SequencePool.headers 4) items loop earlier target)
    (size : hash.length = 20) :
    ∃ next,
      VerifiedItem flags hash signature key ptr address array origin target u z done next ok := by
  have slots := h.resources.2.2.2
  obtain ⟨t, inputs⟩ := h.consume size
  cases ok
  · obtain ⟨placed, trace, pc, tls, regs, mem⟩ := inputs.pushFalse size
    have src := h.source.after inputs.falseReads.1
    have control := h.readerState equal inputs.falseReads
    obtain ⟨head, item⟩ := inputs.falseSlot
    have caller := inputs.falseCaller
    rw [← mem] at src control head item caller
    obtain ⟨next, steps, point, seg, reg, keep⟩ :=
      control.depth (src.inputCode size).1 pc regs head
    refine ⟨next, ?_, point, seg.trans tls, reg, ?_, ?_, slots, ?_, ?_, ?_⟩
    · exact ⟨t, inputs, trace.trans steps, keep.trans mem⟩
    all_goals rw [keep]
    exacts [head, item, control, src, caller]
  obtain ⟨req, request⟩ := inputs.requestTrue size
  obtain ⟨alloc, ready⟩ := request.receive
  obtain ⟨placed, trace, pc, tls, regs, mem⟩ := ready.push size
  have src := h.source.after ready.readAfter.1
  have control := h.readerState equal ready.readAfter
  have stack := ready.stack
  have caller := ready.callerAfter
  rw [← mem] at src control stack caller
  obtain ⟨next, steps, point, seg, reg, keep⟩ :=
    control.depth (src.inputCode size).1 pc regs stack.header
  refine ⟨next, ?_, point, seg.trans tls, reg, ?_, ?_, slots, ?_, ?_, ?_⟩
  · exact ⟨t, alloc, ready, trace.trans steps, keep.trans mem⟩
  all_goals rw [keep]
  exacts [stack.header, stack, control, src, caller]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
