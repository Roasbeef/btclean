import BtcLean.Impl.ISA.X86.VerifySavedPairMethodSpills
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerOutput
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodOutput
import BtcLean.Impl.ISA.X86.VerifyItemMethodRejected

/-!
  # The false result and the consensus NULLFAIL test with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The actual signature result slot receives zero.
  * The active script stays inline and no script delete is due.
  * Caller frames and both input slots survive the result write.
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

/-- The measured negative return stores zero in the original
result byte and reaches the success epilogue with one in RAX. -/
theorem ItemMethodRejected.output
    (h : ItemMethodRejected hash signature ptr address array entry back)
    (gate : ItemAtMethod flags hash signature [] ptr address array result entry)
    (size : hash.length = 20) :
    ∃ t, CheckedTrace permissions back t ∧ t.pc = coreAMD64EvalCheckSigBase + 605 ∧
      t.mem = storeLE 1 back.mem (sp + 178) 0 ∧ t.fsBase = 0x6000 ∧
      t.regs 4 = helperSP ∧ t.regs 0 = 1 := by
  have code := h.memory.source.checkSigCode size
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  have mask := (h.kept 13 (by decide)).trans gate.kept.2.1
  have dst := (h.kept 15 (by decide)).trans gate.kept.2.2.2.2.2
  have reached := Eval.Consensus.negative (fs := back.fsBase) (f := back.flags) code ex
    h.frame.1 h.result.2 mask dst (writable (by decide) (by decide)) (readable (by decide))
    (separate (by decide) (by decide) (by decide)) h.success
  rw [← h.result.1] at reached
  obtain ⟨_, z, path, pc, mem, tls, top, one⟩ := reached
  have trace : CheckedTrace permissions back z := path
  obtain ⟨n, count, room⟩ := h.memory.direct size
  have measured : readLE z.mem (helperSP + 76) 4 = word n := by
    rw [mem]
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 178) 1 (helperSP + 76) 4).read_store ..).trans count
  obtain ⟨_, t, steps, next, seg, same, regs⟩ := localCode
    (fs := z.fsBase) (f := z.flags) (Eval.preserve trace code ex) ex top
      (readable (by decide)) measured room
  rw [← pc] at steps
  exact ⟨t, trace.trans steps, next, same.trans mem, seg.trans (tls.trans h.frame.2.1),
    (congrFun regs 4).trans top, (congrFun regs 0).trans one⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
