import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReleased

/-!
  # The false CHECKSIG item survives the interpreter return

  The locking program exhausted its bytes without triggering
  an interpreter fault. The outer verifier still has to test
  the single remaining empty vector.

  Checked claims:
  * `AtFalse.exit` follows the checked reader release, canary
    and register restores to the actual VerifyScript +523 link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {next : State} {a : Word}
variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- EvalScript returns success with status zero and a single
empty byte vector, retaining its allocation and both call frames. -/
structure FalseEval (hash signature key : List UInt8) (ptr address array : Word)
    (v u t : State) (copy : CheckerCopy := none)
    (deep : Bool := false) : Prop where
  /-- The path contains the same result, release and checked epilogue. -/
  via : ∃ next back, AtFalse hash signature key ptr address array v u next copy deep ∧
    FalseReleased hash array next back deep ∧ Returns permissions back (· = t) ∧
    t.mem = back.mem
  /-- The saved registers belong to the original locking call. -/
  restored : ∃ s, EvalCall coreAMD64VerifyScriptBase sp 0x6000 registers 523
    (registers 6) 2304 s ∧ GetOp.Restored s.regs t.regs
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
  caller : Caller t.mem
  /-- The locking program and loader images survive. -/
  source : Source hash t.mem deep
  /-- The successful execution recorded zero. -/
  ok : (readLE t.mem (registers 9) 4).truncate 32 = 0

/-- The reported success and actual false stack item reach
VerifyScript together after reader deletion and the checked RET. -/
theorem AtFalse.exit (h : AtFalse hash signature key ptr address array v u next copy deep)
    (size : hash.length = 20) :
    ∃ t, FalseEval hash signature key ptr address array v u t copy deep := by
  obtain ⟨back, ready⟩ := h.released size
  obtain ⟨_, _, old, _⟩ := h.via
  have slots := old.start.resources.2.2.2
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
    ⟨s, call, keep⟩, pc, tls, yes, ?_, ?_, slots, ?_, ?_, ?_⟩
  all_goals rw [mem]
  exacts [ready.head, ready.item, ready.caller, ready.source, ready.ok]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
