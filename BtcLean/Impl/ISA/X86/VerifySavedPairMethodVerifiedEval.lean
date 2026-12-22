import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResultDropped

/-!
  # The checked return to VerifyScript after CHECKSIG

  Use the same guarded epilogue for both result items. The interpreter
  returns one even when the last item is false.

  Checked claims:
  * The original verifier resumes at +523 with its registers restored.
  * The single item and a zero status survive the interpreter RET.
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

/-- The locking interpreter returns success to the verifier with the
actual checker item, original saved registers and status zero. -/
structure VerifiedEval (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u z done t : State) (ok : Bool) : Prop where
  /-- The path contains the same result, release and checked epilogue. -/
  via : ∃ next back,
    VerifiedItem flags hash signature key ptr address array origin target u z done next ok ∧
    ResultDropped flags hash signature key array origin next back ok ∧
    Returns permissions back (· = t) ∧ t.mem = back.mem
  /-- The actual locking call's saved registers are restored. -/
  restored : GetOp.Restored origin.regs t.regs
  /-- The verifier next tests the result. -/
  pc : t.pc = coreAMD64VerifyScriptBase + 523
  /-- The guard base survives. -/
  tls : t.fsBase = 0x6000
  /-- The locking program executed successfully. -/
  yes : t.regs 0 = 1
  /-- The main stack has one item in a four-slot allocation. -/
  head : Core.Output.Header t.mem (sp + 1984#64) array (array + 24) (array + 96#64)
  /-- The single item represents the verifier's Boolean. -/
  item : VerifiedTop array t.mem ok
  /-- All four physical slots remain allocated. -/
  slots : DataAllocation live permissions array 96
  /-- The original saved registers and return links survive. -/
  caller : Original flags signature key origin t.mem
  /-- The locking program and loader images survive. -/
  source : Source hash t.mem true
  /-- The successful execution recorded zero. -/
  status : (readLE t.mem (registers 9) 4).truncate 32 = 0

/-- The reported success and actual stack item reach
VerifyScript together after reader deletion and the checked RET. -/
theorem VerifiedItem.exit
    (h : VerifiedItem flags hash signature key ptr address array origin target u z done next ok)
    (size : hash.length = 20) :
    ∃ t, VerifiedEval flags hash signature key ptr address array origin target u z done t ok := by
  obtain ⟨back, ready⟩ := h.released size
  obtain ⟨call, saved, _⟩ := ready.caller.caller
  have code := region_mapped (ready.source.inputCode size).1 0 2048
  have exec : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have ex := region_span exec (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have run := Eval.retireAfter (f := back.flags) true code (readable (by decide))
    call.2.2.1 saved ready.regs.2.2.1 ready.regs.2.2.2 ex
  have eq : (⟨coreAMD64EvalScriptBase + 1438, back.regs, back.flags,
      back.mem, 0x6000⟩ : State) = back := by rw [← ready.pc, ← ready.regs.1]
  rw [eq] at run
  obtain ⟨before, t, trace, dec, last, pc, tls, keep, yes, mem⟩ := run
  refine ⟨t, ⟨next, back, h, ready, ⟨before, t, trace, dec, last, rfl⟩, mem⟩,
    keep, pc, tls, yes, ?_, ?_, h.slots, ?_, ?_, ?_⟩
  all_goals rw [mem]
  exacts [ready.head, ready.item, ready.caller, ready.source, ready.status]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
