import BtcLean.Impl.ISA.X86.EvalCheckerRejoin
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEmpty

/-!
  # False CHECKSIG publication in the concrete caller

  The opcode byte comes from the same final reader as the two
  input vectors. The two releases keep both the script and linked
  false-vector globals available to the checked client.

  Checked claims:
  * The actual opcode is 172 after the helper call.
  * Both empty-vector branches lead to EvalScript +638 with a
    one-header stack update and restored loop registers.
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

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The opcode field remains 172 through the dispatch, checker
call and checked helper return. -/
theorem CheckerExit.opcode {ok : Bool}
    (h : CheckerExit hash signature key ptr address array v u done copy ok deep) :
    readLE done.mem (sp + 180#64) 4 = 172 := by
  obtain ⟨_, _, bound, keep, _⟩ := h.preserved
  obtain ⟨_, _, _, _, _, dispatch⟩ := bound.start.via
  obtain ⟨_, _, _, _, _, _, op, _⟩ := dispatch.read.via
  have gap : DisjointRead (sp + 100#64) 4 (sp + 180#64) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [keep.read _ _ (held (by decide))
      (by cases deep <;> exact separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)),
    dispatch.mem, Eval.charge, gap.read_store, op]

/-- The false item occupies the original first slot. -/
def falseMemory (m : Memory) (array : Word) :=
  Eval.Equal.published (initialized m array) array 0 (sp + 1984#64) 0

/-- The spare header is separate from every live frame and mapped global. -/
theorem ConsumedInputs.apart
    (h : ConsumedInputs hash signature key ptr address array v u done t copy deep)
    {a : Word} {k : Nat} (span : Span live a k) :
    DisjointRead array 24 a k := by
  simpa using (h.start.stack.apart span).flip.storeField 0 24 (by decide)

/-- The checked path reloads the false byte and empties the first slot.
The ordinary CHECKSIG opcode joins the stack limit test. -/
theorem ConsumedInputs.push
    (h : ConsumedInputs hash signature key ptr address array v u done t copy deep)
    (size : hash.length = 20) :
    ∃ next, CheckedTrace permissions t next ∧ next.pc = coreAMD64EvalScriptBase + 638 ∧
      next.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) next.regs ∧
      next.mem = falseMemory t.mem array := by
  obtain ⟨_, _, two⟩ := h.via
  have src := h.start.source.after h.reads.1
  have image := (src.inputCode size).1
  have empty := (src.globals size).1.2.1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have head := (h.reads.2 160 8 (by decide)).trans h.start.main
  have bit := (h.reads.2 178 1 (by decide)).trans h.start.result.2
  have op := (h.reads.2 180 4 (by decide)).trans h.start.opcode
  have space : UserSpan permissions.writable array 24 := by
    simpa [UserSpan] using h.start.stack.storage.2.2.2.1.field 0 24 (by decide)
  obtain ⟨_, w, trace, loc, seg, top, bp, script, dst, source, zero, len, cleared⟩ :=
    startFalse image two.pc ex two.regs.2.1 two.stack head h.head (by simp) bit empty
      (readable (by decide)) (readable (by decide)) (readable (by decide)) space
  obtain ⟨_, next, steps, pc, tls, rsp, rbp, kept, mem⟩ :=
    endFalse (Eval.preserve trace image ex) loc ex bp dst source zero len cleared head h.head op
      empty (readable (by decide)) (readable (by decide)) (readable (by decide)) space
      (writable (by decide) (by decide)) (h.apart (held (by decide))) (h.apart (held (by decide)))
      (separate (by decide) (by decide) (by decide)) (h.apart (held (by decide)))
  exact ⟨next, trace.trans steps, pc, tls.trans (seg.trans two.tls),
    ⟨rsp.trans (top.trans two.regs.1), rbp, kept.trans (script.trans two.regs.2.2)⟩, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
