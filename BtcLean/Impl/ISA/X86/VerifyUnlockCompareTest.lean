import BtcLean.Impl.ISA.X86.VerifyUnlockCompareReply
import BtcLean.Impl.ISA.X86.EvalEqualTest

/-!
  # The linked equality result before dropping the operands

  The caller tests the returned EAX and materializes equality in
  R13B. The previous signature and key, both operands and the
  unconsumed OP_CHECKSIG are still present.

  Checked claims:
  * The test uses only the low 32 bits of each allowed comparison
    reply, independently of volatile registers and scratch.
  * The four occupied slots and input suffix survive to +17771.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}


open Core.StackItems (prior)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out : State}

/-- The condition recorded by the linked caller with both operands
still live and the same four entries in the original array. -/
structure Compared (hash signature key : List UInt8) (ptr address array fresh : Word)
    (target back out : State) : Prop where
  /-- The caller executed its test, flag consumer and jump. -/
  trace : CheckedTrace permissions back out
  /-- The next block precedes both releases. -/
  pc : out.pc = coreAMD64EvalScriptBase + 17771
  /-- The interpreter retains its thread base. -/
  tls : out.fsBase = 0x6000
  /-- No instruction changed the incoming clear direction flag. -/
  direction : out.directionFlag = false
  /-- The script, frame and stack registers are still live. -/
  regs : Eval.Live sp (registers 6) out.regs
  /-- The two saved bounds include all four entries. -/
  bounds : out.regs 3 = array + 96 ∧ out.regs 14 = array
  /-- The Boolean byte compares the original key hash with the literal. -/
  equal : (out.regs 13).truncate 8 = if Hash160.hash160 key = hash then 1 else 0
  /-- The signature, key, digest and commitment are all still allocated. -/
  stack : MainStack permissions live out.mem sp array 4
    (hashItems ptr address fresh signature key ++ [(payload 3, hash)])
  /-- The script cursor still points at OP_CHECKSIG. -/
  iter : readLE out.mem (sp + 184#64) 8 = data + 24
  /-- The sole remaining instruction is unconsumed. -/
  rest : Core.ScriptRange out.mem (data + 24) (data + 25) [172]
  /-- Memory outside the link and library scratch is unchanged. -/
  frame : Framed target.mem out.mem (scratchAt (sp - 8)) 4104

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The zero flag from the actual return register determines R13B
while both argument regions and the unread suffix are live. -/
theorem AtCompare.test
    (h : AtCompare hash signature key ptr address array fresh call result v invoked)
    (reply : CompareReply invoked ret) (state : CompareBack array ret v back) :
    ∃ out, Compared hash signature key ptr address array fresh v back out := by
  obtain ⟨_, _, _, _, _, handler⟩ := h.prior.1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have image := externalCode (fun a n gap => state.frame a n gap.2)
    (Eval.preserve handler.route handler.read.frame.image ex) ex (held (by decide +kernel))
  have mapped := region_mapped image 18118 11
  have allowed := region_span ex (by decide +kernel : 18118 + 11 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Equal.choose_eq] at mapped allowed
  have run := Eval.Equal.test (f := back.flags) (r := back.regs) (fs := back.fsBase)
    mapped allowed
  rw [show coreAMD64EvalScriptBase + 18118 + 0 = coreAMD64EvalScriptBase + 18118 from rfl,
    ← state.pc] at run
  obtain ⟨_, out, trace, pc, tls, mem, sp', bp, script, last, first, bit⟩ := run
  have path : CheckedTrace permissions back out := trace
  have frame : Framed v.mem out.mem (scratchAt (sp - 8)) 4104 := mem.symm ▸ state.frame
  refine ⟨out, path, pc, tls.trans state.tls, path.direction.trans state.direction,
    ⟨sp'.trans state.regs.1, bp.trans state.regs.2.1, script.trans state.regs.2.2⟩,
    ⟨last.trans state.last, first.trans state.first⟩,
    ?_, handler.stack.after ?_ (fun a n gap => frame a n (gap _ _ (held (by decide)))),
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans handler.iter,
    ?_, frame⟩
  · simpa only [state.result, h.zero ret reply] using bit
  · have clear : DisjointRead (scratchAt (sp - 8)) 4104 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact handler.stack.header.after fun i hi => frame _ _ (clear.field i 8 hi)
  have clear : DisjointRead (scratchAt (sp - 8)) 4104 (data + 24) 1 :=
    separate (by decide) (by decide) (by decide)
  apply handler.rest.after
  intro i hi
  have kept := frame _ _ (clear.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at kept
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) kept

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
