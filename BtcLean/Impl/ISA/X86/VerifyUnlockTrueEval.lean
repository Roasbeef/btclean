import BtcLean.Impl.ISA.X86.VerifyUnlockTrueReleased

/-!
  # Returning the x86-64 true CHECKSIG stack to VerifyScript

  A balanced locking interpreter has reported success. The outer
  verifier can now inspect the actual allocated byte.

  Checked claims:
  * The checked interpreter return restores the caller with its owned true item.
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
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The locking interpreter actually returned to VerifyScript, leaving
one byte on the stack and a zero error code. -/
structure TrueEval (hash signature key : List UInt8) (ptr address array : Word)
    (v u done t : State) (copy : CheckerCopy)
    (deep : Bool := false) : Prop where
  /-- The path includes the releases, allocation, publication and the final RET. -/
  via : ∃ next back, AtTrue hash signature key ptr address array v u done next copy deep ∧
    TrueReleased hash array next back deep ∧ Returns permissions back (· = t) ∧
    t.mem = back.mem
  /-- The callee restored the register set from the original locking call. -/
  restored : ∃ s, EvalCall coreAMD64VerifyScriptBase sp 0x6000 registers 523
    (registers 6) 2304 s ∧ GetOp.Restored s.regs t.regs
  /-- The outer verifier next tests the stack. -/
  pc : t.pc = coreAMD64VerifyScriptBase + 523
  /-- The guard base survives. -/
  tls : t.fsBase = 0x6000
  /-- The interpreter ran the entire locking program successfully. -/
  yes : t.regs 0 = 1
  /-- The physical stack still contains the true item. -/
  stack : MainStack permissions live t.mem sp array 4 [(payload 2, [1])]
  /-- The original saved registers and return links survive. -/
  caller : Caller t.mem
  /-- The locking program and loader images survive. -/
  source : Source hash t.mem deep
  /-- The successful execution recorded zero. -/
  ok : (readLE t.mem (registers 9) 4).truncate 32 = 0

/-- The interpreter returns its owned one-byte stack through the
saved link to the top-item test in the original verifier. -/
theorem AtTrue.exit (h : AtTrue hash signature key ptr address array v u done next copy deep)
    (size : hash.length = 20) :
    ∃ t, TrueEval hash signature key ptr address array v u done t copy deep := by
  obtain ⟨back, ready⟩ := h.released size
  obtain ⟨_, _, s, call, saved, _⟩ := id ready.caller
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
    ⟨s, call, keep⟩, pc, tls, yes, ?_, ?_, ?_, ?_⟩
  all_goals rw [mem]
  exacts [ready.stack, ready.caller, ready.source, ready.ok]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
