import BtcLean.Impl.ISA.X86.VerifyNullMethodOutput
import BtcLean.Impl.ISA.X86.VerifyNullPost
import BtcLean.Impl.ISA.X86.VerifyZeroKeyPopMatch
import BtcLean.Impl.ISA.X86.VerifyZeroKeySigDispatch
import BtcLean.Impl.ISA.X86.VerifyZeroKeySigCall
import BtcLean.Impl.ISA.X86.VerifyZeroKeySigCarry
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerCaller
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodFalse
import BtcLean.Impl.ISA.X86.VerifyNullMethodControl

/-!
  # Loop fields after the final CHECKSIG with an empty key

  The helper may write its result byte and nested scratch. The
  fields for normal loop termination lie outside these writes.

  Checked claims:
  * Exactly four non-push opcodes were charged.
  * The reader is at the end and every conditional is closed.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers reader signatureBuffer)
open Core.StackItems (Items)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash signature : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back
    prev ip handler loop earlier returned : State}
  {items : Items}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The final dispatch retains the measured version check and
balanced conditional depth of the reached comparison frame. -/
theorem ZeroKeySigDispatched.exitFields
    (site : ZeroKeySigDispatched flags hash signature origin checked entry)
    (pass : ZeroKeyMatched flags signature (Core.SequencePool.headers 4) origin
      target prev checked)
    (handler : ZeroKeyEqualAt hash (Core.SequencePool.headers 4) items loop earlier target) :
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

/-- The helper returns to CHECKSIG with the final byte charged,
the reader exhausted and no conditional open. -/
theorem ZeroKeySigDispatched.control
    (site : ZeroKeySigDispatched flags hash signature origin checked ip)
    (pass : ZeroKeyMatched flags signature (Core.SequencePool.headers 4) origin target prev checked)
    (equal : ZeroKeyEqualAt hash (Core.SequencePool.headers 4) items loop earlier target)
    (keep : CheckerReads ip.mem heap) :
    FalseControl heap ∧ readLE heap (sp + 180#64) 4 = 172 := by
  obtain ⟨_, _, _, handler⟩ := site.via
  obtain ⟨one, depth⟩ := site.exitFields pass equal
  unfold CheckerReads at keep
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      all_goals simp (disch := exact separate (by decide) (by decide) (by decide))
        only [Eval.References, keep]
      exacts [site.fields.refs, site.fields.last, site.fields.active, site.fields.version,
        site.fields.main, site.fields.status, site.fields.alt]
    all_goals simp (disch := exact separate (by decide) (by decide) (by decide))
      only [Core.Output.Header, BitVec.add_assoc, BitVec.reduceAdd, keep]
    exacts [one, depth, handler.count, handler.iter, handler.empty]
  obtain ⟨_, _, _, _, _, _, op, _⟩ := handler.read.via
  have gap : DisjointRead (sp + 100#64) 4 (sp + 180#64) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [keep _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)),
    handler.mem, Eval.charge, gap.read_store, op]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
