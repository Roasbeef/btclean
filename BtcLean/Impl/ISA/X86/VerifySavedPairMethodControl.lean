import BtcLean.Impl.ISA.X86.VerifySavedPairMethodFalse
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerControl

/-!
  # Retaining the actual interpreter's loop fields

  The public key and signature have been released. The main
  end pointer has advanced to the null item. The threshold,
  program cursor and branch depth still come from the original
  locking interpreter.

  Checked claims:
  * The one-byte success flag and balanced depth survive.
  * Four counted operations and the final cursor remain visible.
  * The empty reader retains its twenty-byte allocation.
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

/-- The final dispatch retains the measured version check and
balanced conditional depth of the reached comparison frame. -/
theorem SigDispatched.exitFields
    (site : SigDispatched flags hash signature key ptr address origin checked entry)
    (pass : Matched flags signature key (Core.SequencePool.headers 4) ptr address origin
      target prev checked)
    (handler : EqualAt hash (Core.SequencePool.headers 4) items loop earlier target) :
    readLE entry.mem (sp + 66#64) 1 = 1 ∧ (readLE entry.mem (sp + 96#64) 4).truncate 32 = 0 := by
  obtain ⟨_, _, loop, arrived⟩ := site.via
  have same (off : Word) (k : Nat) (fit : off.toNat + k ≤ 1856)
      (gap : DisjointRead (sp + 100#64) 4 (sp + off) k)
      (pos : DisjointRead (sp + 108#64) 4 (sp + off) k)
      (op : DisjointRead (sp + 180#64) 4 (sp + off) k)
      (iter : DisjointRead (sp + 184#64) 8 (sp + off) k)
      (head : DisjointRead (sp + 288#64) 24 (sp + off) k) :
      readLE entry.mem (sp + off) k = readLE earlier.mem (sp + off) k := by
    rw [(arrived.carry loop).2.slot _ _ fit gap pos op iter head, pass.reads.2 _ _ fit,
      handler.mem, Eval.charge, gap.read_store]
  simpa (disch := first | decide | exact separate (by decide) (by decide) (by decide))
    only [same] using And.intro handler.read.frame.one handler.read.frame.depth

/-- The loop fields needed for successful interpreter exit remain
available after both releases and publication of the false item. -/
theorem EmptyPair.control
    (h : EmptyPair flags hash signature key ptr address array origin target u done t)
    (equal : EqualAt hash (Core.SequencePool.headers 4) items loop earlier target) :
    FalseControl (falseMemory t.mem array) := by
  obtain ⟨_, _, ip, _, pass, bound, keep, _⟩ := h.start.preserved
  obtain ⟨_, _, _, handler⟩ := bound.start.via
  obtain ⟨one, depth⟩ := bound.start.exitFields pass equal
  have same (off : Word) (k : Nat) (fit : off.toNat + k ≤ 1856)
      (a : DisjointRead (scratchAt (sp - 8)) 4104 (sp + off) k)
      (b : DisjointRead signatureBuffer 784 (sp + off) k)
      (c : DisjointRead (sp + 56) 8 (sp + off) k)
      (d : DisjointRead (sp + 178) 1 (sp + off) k) :
      readLE (falseMemory t.mem array) (sp + off) k = readLE ip.mem (sp + off) k :=
    (h.readAfter.2 _ _ fit).trans (keep _ _ a b c d)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals simp (disch := first | decide |
      exact separate (by decide) (by decide) (by decide))
      only [Eval.References, same]
    exacts [bound.start.fields.refs, bound.start.fields.last, bound.start.fields.active,
      bound.start.fields.version, bound.start.fields.main, bound.start.fields.status,
      bound.start.fields.alt]
  all_goals simp (disch := first | decide |
      exact separate (by decide) (by decide) (by decide))
    only [Core.Output.Header, BitVec.add_assoc, BitVec.reduceAdd, same]
  exacts [one, depth, handler.count, handler.iter, handler.empty]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
