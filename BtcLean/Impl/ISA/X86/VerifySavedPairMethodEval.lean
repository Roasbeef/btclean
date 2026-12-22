import BtcLean.Impl.ISA.X86.VerifySavedPairMethodReader
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerInterpreter

/-!
  # Returning true with the sole false stack item

  The interpreter's success means it finished the script. The
  verifier still needs to inspect the final item. That item is
  the empty byte vector written after the false signature check.

  Checked claims:
  * The actual guard, frame and +523 return link are restored.
  * The verifier receives success, status zero and the null item.
  * The optional P2SH backup remains live.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

open Eval.InlineInsert
variable {ip prev invoke : State}

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}

variable {next earlier loop : State}

/-- The actual locking interpreter returns true to the verifier
with its sole null item, original registers and status zero. -/
structure FalseResult (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u t : State) : Prop where
  /-- The path contains the same result, release and checked epilogue. -/
  via : ∃ next back, FalseItem flags hash signature key ptr address array origin target u next ∧
    ReaderDropped flags hash signature key array origin next back ∧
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
  /-- The single item is empty. -/
  item : Core.Output.Header t.mem array 0 0 0
  /-- All four physical slots remain allocated. -/
  slots : DataAllocation live permissions array 96
  /-- The original saved registers and return links survive. -/
  caller : Original flags signature key origin t.mem
  /-- The locking program and loader images survive. -/
  source : Source hash t.mem
  /-- The successful execution recorded zero. -/
  ok : (readLE t.mem (registers 9) 4).truncate 32 = 0

/-- The reported success and actual false stack item reach
VerifyScript together after reader deletion and the checked RET. -/
theorem FalseItem.exit
    (h : FalseItem flags hash signature key ptr address array origin target u next)
    (size : hash.length = 20) :
    ∃ t, FalseResult flags hash signature key ptr address array origin target u t := by
  obtain ⟨back, ready⟩ := h.released size
  obtain ⟨_, _, old, _⟩ := h.via
  have slots := old.start.resources.2.2.2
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
    keep, pc, tls, yes, ?_, ?_, slots, ?_, ?_, ?_⟩
  all_goals rw [mem]
  exacts [ready.head, ready.item, ready.caller, ready.source, ready.ok]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
