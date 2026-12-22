import BtcLean.Impl.ISA.X86.VerifySavedPairMethodControl
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerDepth

/-!
  # The flagged false stack passes the interpreter limit

  The last CHECKSIG result has exactly one item on the main
  stack. The checked depth test uses the original empty alternate
  stack and carries both saved caller frames into final cleanup.

  Checked claims:
  * The caller reaches EvalScript +723 with one empty vector.
  * The branch, cursor, flags and original backup survive.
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

/-- The linked CHECKSIG publishes a sole null result and reaches
the final loop increment with both saved callers. -/
structure FalseItem (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u next : State) : Prop where
  /-- Both checked releases precede the checked publication and depth test. -/
  via : ∃ done t, EmptyPair flags hash signature key ptr address array origin target u done t ∧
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
  source : Source hash next.mem
  /-- Both incoming return frames are intact. -/
  caller : Original flags signature key origin next.mem

/-- The last release leads to the checked publication of false
and an ordinary continuation with one live empty item. -/
theorem EmptyPair.limit
    (h : EmptyPair flags hash signature key ptr address array origin target u done t)
    (equal : EqualAt hash (Core.SequencePool.headers 4) items loop earlier target)
    (size : hash.length = 20) :
    ∃ next, FalseItem flags hash signature key ptr address array origin target u next := by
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
