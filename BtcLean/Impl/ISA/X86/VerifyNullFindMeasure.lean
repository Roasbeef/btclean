import BtcLean.Impl.ISA.X86.VerifyNullFindCall

/-!
  # Measuring the null signature's push on x86-64

  Checked claims:
  * The prologue uses the caller's count and preserves the saved frame.
  * The canonical empty push takes the one-byte path.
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
  {flags : Script.Flags} {origin start : State}

/-- The prologue reads the same physical length stored by the caller.
The frame saves its real registers and guard before the count test. -/
theorem measureCaller
    {n : Nat} (call : FindCall last first)
    (count : readLE last.mem (pushObject + 28) 4 = word (physicalCount n))
    (small : physicalCount n ≤ 784) :
    ∃ after, FindMeasured n last first after := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have write : UserSpan permissions.writable findSP 184 := writable (by decide) (by decide)
  obtain ⟨_, middle, steps, pc, fs, saved, rsp, a, c⟩ :=
    save (f := first.flags) (fs := first.fsBase) call.code ex call.frame.1 write
  rw [show coreAMD64FindAndDeleteBase + 0 = coreAMD64FindAndDeleteBase from rfl, ← call.pc] at steps
  change CheckedTrace permissions first middle at steps
  have frame : Scan.Framed last.mem middle.mem findSP 192 := saved.symm ▸ call.savedFrame
  have tls := fs.trans call.frame.2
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
  exact ⟨after, call, steps.trans path, stop, mem, ⟨top, keep.trans tls⟩,
    ⟨obj, push⟩, raw, sub, flags⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- FindAndDelete branches on the inline count of one read from
the temporary containing OP_0. -/
theorem NullBuiltPush.measure
    (b : NullBuiltPush flags hash key array origin start t done last)
    (size : hash.length = 20) :
    ∃ first after, FindMeasured 1 last first after := by
  obtain ⟨first, call⟩ := b.pushed.callFind size
  exact ⟨first, measureCaller (n := 1) call b.pushLength (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
