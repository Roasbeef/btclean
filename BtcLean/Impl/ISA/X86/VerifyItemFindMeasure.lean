import BtcLean.Impl.ISA.X86.VerifyItemFindObjects
import BtcLean.Impl.ISA.X86.VerifyUnlockFindMeasure
import BtcLean.Impl.ISA.X86.VerifySavedPairFindMeasure

/-!
  # The real FindAndDelete call after the flagged builder with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * Both scripts reach the linked deletion routine.
  * The helper saves its inputs and reads the original push count.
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
open Eval.Deletion

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags} {begin finish : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On the actual matched path, EvalChecksig passes the original
locking script and the complete canonical push to FindAndDelete. -/
theorem ItemAtPush.callFind
    (h : ItemAtPush hash signature key ptr address array buffer s t done last)
    (size : hash.length = 20) :
    ∃ first, FindCall last first := by
  obtain ⟨top, tls, df⟩ := h.returned.frame
  have code := h.source.checkSigCode size
  obtain ⟨_, first, steps, pc, fs, mem, rsp, a, b, kept⟩ :=
    Eval.Deletion.callFind (f := last.flags) (fs := last.fsBase) code
      (executable (by decide) (by decide +kernel)) top h.returned.storage.1
      (writable (by decide) (by decide))
  rw [← h.returned.pc] at steps
  change CheckedTrace permissions last first at steps
  exact ⟨first, steps, pc, Eval.preserve steps (h.source.findCode size)
    (executable (by decide) (by decide +kernel)), mem, ⟨rsp, fs.trans tls⟩, ⟨a, b⟩,
    kept, steps.direction.trans df⟩

/-- The measured size test uses the actual current count of the
signature push and saves its guard from the undisturbed TLS slot. -/
theorem ItemBuiltPush.measure
    (b : ItemBuiltPush hash signature key ptr address array buffer s t done last)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ first after, FindMeasured (Script.pushEncoding signature).length last first after := by
  obtain ⟨first, call⟩ := b.pushed.callFind size
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have write : UserSpan permissions.writable findSP 184 := writable (by decide) (by decide)
  obtain ⟨_, middle, steps, pc, fs, saved, rsp, a, c⟩ :=
    save (f := first.flags) (fs := first.fsBase) call.code ex call.frame.1 write
  rw [show coreAMD64FindAndDeleteBase + 0 = coreAMD64FindAndDeleteBase from rfl, ← call.pc] at steps
  change CheckedTrace permissions first middle at steps
  have frame : Scan.Framed last.mem middle.mem findSP 192 := saved.symm ▸ call.savedFrame
  have tls := fs.trans call.frame.2
  have count := (b.count limit).1
  have small : physicalCount (Script.pushEncoding signature).length ≤ 784 := by
    have := Spend.signatureTotal limit
    unfold physicalCount
    split <;> omega
  obtain ⟨_, after, path, stop, keep, mem, top, obj, push, raw, sub, flags⟩ :=
    Eval.Deletion.measure (f := middle.flags) (fs := middle.fsBase)
      (guard := readLE last.mem (0x6000 + 40) 8) (Eval.preserve steps call.code ex) ex
      rsp (a.trans call.args.1) (c.trans call.args.2) write
      (by rw [tls]; exact readable (by decide))
      (by rw [tls]; exact frame _ _ (separate (by decide) (by decide) (by decide)))
      (by rw [tls]; exact separate (by decide) (by decide) (by decide))
      ((frame _ _ (separate (by decide) (by decide) (by decide))).trans count) small
      (readable (by decide)) (separate (by decide) (by decide) (by decide))
  rw [← pc] at path
  rw [saved] at mem
  exact ⟨first, after, call, steps.trans path, stop, mem, ⟨top, keep.trans tls⟩,
    ⟨obj, push⟩, raw, sub, flags⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
