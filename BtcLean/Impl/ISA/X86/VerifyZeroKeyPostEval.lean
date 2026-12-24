import BtcLean.Impl.ISA.X86.VerifyZeroKeyPostReader
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerInterpreter

/-!
  # The locking interpreter returns true for an empty key

  CHECKSIG itself succeeds with a false result, so EvalScript reports
  success and VerifyScript must test the final stack item.

  Checked claims:
  * The return restores the registers of the actual interpreter call.
  * Status is zero before the final truth test.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature : List UInt8} {flags : Script.Flags} {origin done next : State}
  [supplied : Core.CallerMemory (BitVec 64)]

open StackCopy (DataAllocation)

/-- The actual locking interpreter returns true to the verifier
with its sole null item, original registers and status zero. -/
structure ZeroKeyFalseResult (flags : Script.Flags) (hash signature : List UInt8)
    (origin done t : State) : Prop where
  /-- The path contains the same result, release and checked epilogue. -/
  via : ∃ next back, ZeroKeyFalseItem flags hash signature origin done next ∧
    ZeroKeyReaderDropped flags hash signature origin next back ∧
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
  head : Core.Output.Header t.mem (sp + 1984#64) (Core.SequencePool.headers 4)
    (Core.SequencePool.headers 4 + 24) (Core.SequencePool.headers 4 + 96#64)
  /-- The single item is empty. -/
  item : Core.Output.Header t.mem (Core.SequencePool.headers 4) 0 0 0
  /-- All four physical slots remain allocated. -/
  slots : DataAllocation live permissions (Core.SequencePool.headers 4) 96
  /-- The original saved registers and return links survive. -/
  caller : ZeroKeyOriginal flags signature origin t.mem
  /-- The locking program and loader images survive. -/
  source : Source hash t.mem
  /-- The successful execution recorded zero. -/
  ok : (readLE t.mem (registers 9) 4).truncate 32 = 0

/-- The reported success and actual false stack item reach
VerifyScript together after reader deletion and the checked RET. -/
theorem ZeroKeyFalseItem.exit
    (h : ZeroKeyFalseItem flags hash signature origin done next)
    (size : hash.length = 20) :
    ∃ t, ZeroKeyFalseResult flags hash signature origin done t := by
  obtain ⟨back, ready⟩ := h.released size
  obtain ⟨_, old, _⟩ := h.via
  have slots := old.start.resources.2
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

/-- A successful helper return with a false byte reaches the exact
VerifyScript continuation with a single null item. -/
theorem ZeroKeyPost.exit (h : ZeroKeyPost flags hash signature origin done)
    (size : hash.length = 20) :
    ∃ t, ZeroKeyFalseResult flags hash signature origin done t := by
  obtain ⟨_, consumed⟩ := h.consume size
  obtain ⟨_, item⟩ := consumed.limit size
  exact item.exit size

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
