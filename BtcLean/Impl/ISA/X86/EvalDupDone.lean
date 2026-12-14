import BtcLean.Impl.ISA.X86.EvalDupFull

/-!
  # The x86-64 interpreter frame after OP_DUP

  The handler does not use the reader vector as its temporary. Its
  writes stop short of all iterator references and policy words.

  Checked claims:
  * After OP_DUP the loop resumes with the same cursor and end,
    one operation charged and an empty reader vector.
  * The position word is still unchanged at +723.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove afterMove)
open Payload (withBuffer FullCalls)
open StackItems (withItems Items Contents Owned)

variable {count n : Nat} {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {bias fn sp low fs canary stack old ptr buf array fresh : Word} {live : Word → Prop}
  {response : State → Option State} {s t u : State} {bytes : List UInt8} {items : Items}

variable {cursor stop err ret : Word}

/-- The interpreter is ready to increment the first opcode position.
Its reader, script, conditional state and caller saves are intact. -/
def Done (p : Permissions) (base sp fs err ret cursor stop : Word)
    (r : Nat → Word) (t : State) : Prop :=
  t.pc = base + 723 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
    ExitFrame p t.mem base sp fs ret err r ∧ LoopData r t.mem sp ∧
    readLE t.mem (sp + 184#64) 8 = cursor ∧ readLE t.mem (sp + 144#64) 8 = stop ∧
    readLE t.mem (sp + 160#64) 8 = r 7 ∧
    (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 ∧
    (readLE t.mem (sp + 100#64) 4).truncate 32 = 1 ∧
    Output.Header t.mem (sp + 288#64) 0 0 0

/-- The linked release leaves the control words and caller frame
used by the next iteration intact. -/
theorem Source.done
    (env : Source p live s.mem bias sp low fs canary stack old buf bytes count)
    (entry : AtCursor p m r (bias + coreAMD64EvalScriptBase) sp fs err ret cursor stop s)
    (fields : LoopData r s.mem sp)
    (kept : Effects live low sp stack s.mem t.mem)
    (pc : t.pc = bias + coreAMD64EvalScriptBase + 723) (tls : t.fsBase = fs)
    (regs : Live sp (s.regs 12) t.regs) :
    Done p (bias + coreAMD64EvalScriptBase) sp fs err ret cursor stop r t ∧
    readLE t.mem (sp + 108#64) 4 = readLE s.mem (sp + 108#64) 4 := by
  obtain ⟨_, _, before, frame, _, cursorAt, last, main, active, charge, empty⟩ := entry
  have same := env.slot kept
  refine ⟨⟨pc, tls, before.2.2 ▸ regs, env.exit kept frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    same _ _ (by decide) (by decide)⟩
  · simp (disch := decide) only [LoopData, References, same]
    exact fields
  · exact (same _ _ (by decide) (by decide)).trans cursorAt
  · exact (same _ _ (by decide) (by decide)).trans last
  · exact (same _ _ (by decide) (by decide)).trans main
  · rw [same _ _ (by decide) (by decide)]
    exact active
  · rw [same _ _ (by decide) (by decide)]
    exact charge
  simp (disch := decide) only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd, same]
  simpa only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] using empty

end BtcLean.Impl.ISA.X86.Eval.Dup
