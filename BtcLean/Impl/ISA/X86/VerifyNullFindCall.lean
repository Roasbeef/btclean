import BtcLean.Impl.ISA.X86.VerifyNullPushLength
import BtcLean.Impl.ISA.X86.VerifyUnlockFindMeasure

/-!
  # Core passes the one-byte pattern to FindAndDelete on x86-64

  The zero-length signature occupies a null stack slot. Its canonical
  push still takes one byte, which the helper reads from inline storage.

  Checked claims:
  * The original null caller still maps the linked deletion routine.
  * The locking script uses its inline length of 25.
  * EvalCheckSig passes the addresses of both local scripts to the helper.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The preserved image includes the linked deletion routine. -/
theorem NullSource.findCode (src : NullSource hash m) (size : hash.length = 20) :
    Mapped coreAMD64FindAndDeleteBase coreAMD64FindAndDelete m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact src.loaded
    (RV64.EngineWitness.Segment.mappedWith (i := imageIndex coreAMD64FindAndDeleteBase)
      (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

omit supplied in
private theorem selfAddress {a : Word} (eq : readLE m a 8 = a) :
    m a = a.truncate 8 := by
  have low : (readLE m a 8).truncate 8 = m a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp (disch := omega) [readLE]
  rw [eq] at low
  exact low.symm

/-- The first opcode excludes an external pointer back into the
same 25-byte inline object. The size field therefore reads 25. -/
theorem AtVectorPush.inlineCode
    (h : AtVectorPush hash signature key ptr address array buffer s t done last) :
    readLE last.mem (scriptCode + 28) 4 = word 25 := by
  rcases h.locking.1 with ⟨count, _⟩ | ⟨_, bad⟩
  · exact count
  have opcode : last.mem (helperSP + 48) = 118 :=
    h.locking.2.contents 0 (by simp [Script.payToPubKeyHashScript])
  rw [selfAddress bad] at opcode
  exact absurd opcode (by decide)

/-- On the actual matched path, EvalCheckSig passes the original
locking script and the complete canonical push to FindAndDelete. -/
theorem AtVectorPush.callFind
    (h : AtVectorPush hash signature key ptr address array buffer s t done last)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
