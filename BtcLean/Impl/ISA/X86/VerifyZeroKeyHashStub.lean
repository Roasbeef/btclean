import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashRecycle
import BtcLean.Impl.ISA.X86.VerifyUnlockHashStub

/-!
  # Checking the digest copy request

  The empty key remains installed while Core drops the empty copy.

  Checked claims:
  * The live vector selects a twenty-byte copy of the digest.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied after ended : State}
  {r : Nat → Word}

/-- The checked caller selects the multi-byte copy from the
current result vector's pointer and end fields. -/
theorem transferZeroKey
    (h : Recycled signature [] (signatureSlot signature) 0 array fresh returned request alloc)
    (base : ZeroKeyRemoved hash signature array fresh call result returned) :
    ∃ stub, AtTransfer array fresh alloc stub := by
  obtain ⟨_, _, _, _, frame, _⟩ := base.control
  obtain ⟨top, bp, _, slot, size, tls, clear⟩ := h.saved
  have code := region_mapped h.image 2969 63
  have exec := region_span frame.exec (by decide +kernel : 2969 + 63 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Hash.transferCode_eq] at code exec
  have digest := (h.frame.digest base.release.slots base.digest).1
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  have run := Eval.Hash.transfer (r := alloc.regs) (f := alloc.flags) (fs := alloc.fsBase)
    code exec top bp slot size h.reply.2 digest frame.access
    (base.stack.storage.2.2.2.1.field 48 24 (by decide))
    ((base.stack.apart (held (by decide))).field 48 24 (by decide) |>.flip)
    (writable (by decide) (by decide)) (by decide)
  rw [← show alloc.pc = coreAMD64EvalScriptBase + 2969#64 + 0 from h.link] at run
  obtain ⟨_, t, path, target, seg, rsp, rbp, script, slotAt,
    dst, src, len, addr, n, df, mem⟩ := run
  have direction : t.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact clear
  have ret : readLE t.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 3032 := by
    rw [mem]
    exact Scan.read_eight ..
  exact ⟨t, path, target, libraryEntry rsp direction ret (by decide),
    ⟨dst, src, len⟩, ⟨rbp, script, slotAt, addr, n, seg.trans tls⟩, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
