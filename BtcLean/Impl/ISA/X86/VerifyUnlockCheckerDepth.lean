import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerControl

/-!
  # Test the live depth of the false CHECKSIG stack

  The published header supplies a count of one. Both alternate
  bounds are null. The ordinary limit comparison falls through
  with the same memory.

  Checked claims:
  * The reached stack passes the depth check at +638.
  * The result at +723 has exactly one null, empty header.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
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
variable {start signed sigEntry keyEntry result : State} {target : Word}

variable {fresh : Word} {call : State}

/-- The actual depth check sees one entry and an empty alternate stack. -/
theorem FalseControl.depth (h : FalseControl t.mem)
    (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript t.mem)
    (pc : t.pc = coreAMD64EvalScriptBase + 638)
    (regs : Eval.Live sp (registers 6) t.regs)
    (head : Core.Output.Header t.mem (sp + 1984#64) array (array + 24) (array + 96#64)) :
    ∃ next, CheckedTrace permissions t next ∧ next.pc = coreAMD64EvalScriptBase + 723 ∧
      next.fsBase = t.fsBase ∧ Eval.Live sp (registers 6) next.regs ∧ next.mem = t.mem := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped image 0 2048
  have fetch := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code fetch
  have run := Eval.limit (n := 1) (k := 0) (fs := t.fsBase) (f := t.flags) code regs.2.1
    (readable (by decide)) (readable (by decide)) h.fields.main head.1 head.2.1
    h.fields.alt.1 h.fields.alt.2 (by decide) (by decide) (by decide) fetch
  rw [← pc] at run
  obtain ⟨_, next, path, point, mem, tls, keep⟩ := run
  exact ⟨next, path, point, tls, ⟨(keep 4 (by decide)).trans regs.1,
    (keep 5 (by decide)).trans regs.2.1, (keep 12 (by decide)).trans regs.2.2⟩, mem⟩

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The interpreter has finished the CHECKSIG operation and passed
its stack limit with a single empty vector. -/
structure AtFalse (hash signature key : List UInt8) (ptr address array : Word)
    (v u next : State) (copy : CheckerCopy := none)
    (deep : Bool := false) : Prop where
  /-- Both checked releases precede the checked publication and depth test. -/
  via : ∃ done t, ConsumedInputs hash signature key ptr address array v u done t copy deep ∧
    CheckedTrace permissions t next ∧ next.mem = falseMemory t.mem array
  /-- The final increment is next. -/
  pc : next.pc = coreAMD64EvalScriptBase + 723
  /-- The segment base remains unchanged. -/
  tls : next.fsBase = 0x6000
  /-- The frame and script registers remain intact. -/
  regs : Eval.Live sp (registers 6) next.regs
  /-- The main vector now holds one item in four slots. -/
  head : Core.Output.Header next.mem (sp + 1984#64) array (array + 24) (array + 96#64)
  /-- The sole item is null and empty. -/
  item : Core.Output.Header next.mem array 0 0 0
  /-- The final cursor and reader values survived. -/
  control : FalseControl next.mem
  /-- The live script and loader bytes are available. -/
  source : Source hash next.mem deep
  /-- Both incoming return frames are intact. -/
  caller : Caller next.mem

/-- The last release leads to the checked publication of false
and an ordinary continuation with one live empty item. -/
theorem ConsumedInputs.checked
    (h : ConsumedInputs hash signature key ptr address array v u done t copy deep)
    (equal : AtEqualVerify hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) :
    ∃ next, AtFalse hash signature key ptr address array v u next copy deep := by
  obtain ⟨placed, trace, pc, tls, regs, mem⟩ := h.push size
  have src := h.start.source.after h.readAfter.1
  have control := h.control equal
  obtain ⟨head, item⟩ := h.falseSlot
  have caller := h.callerAfter
  rw [← mem] at src control head item caller
  obtain ⟨next, steps, point, seg, liveRegs, keep⟩ :=
    control.depth (src.inputCode size).1 pc regs head
  refine ⟨next, ⟨done, t, h, trace.trans steps, keep.trans mem⟩, point,
    seg.trans tls, liveRegs, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rwa [keep]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
