import BtcLean.Impl.ISA.X86.VerifyUnlockWriterFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockModeWritten

/-!
  # The live x86-64 signing frame after the first write

  The nested scratch starts below the interpreter's own scratch.
  The transaction, checker, guard and all six saved registers
  remain outside the exact combined region of permitted writes.

  Checked claims:
  * The updated and original memories agree outside the nested frame.
  * The transaction and checker read back from the surviving caller bytes.
  * The constructor returns to a live, executable SignatureHash body.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {method : UInt8}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

variable {scratch : Memory}

/-- The writer frame includes all four KiB of nested scratch. -/
theorem ModeWritten.frame
    (h : ModeWritten method tx i coin hash signature key ptr address array v u t d ctor
      back call scratch out) : WriterFrame d.mem out.mem := by
  intro a n gap
  have low : DisjointRead (scratchAt writerLink) 4096 a n :=
    by simpa using gap.storeField 0 4096 (by decide)
  have obj : DisjointRead writerContext 104 a n := gap.storeField 4728 104 (by decide)
  have before : DisjointRead writerLow 752 a n := gap.storeField 4080 752 (by decide)
  exact (h.writer.frame a n low obj).trans (h.version.frame a n before)

/-- The caller's full checker fields and represented body are still
present in the reached continuation after the first Write response. -/
theorem ModeWritten.fields
    (h : ModeWritten method tx i coin hash signature key ptr address array v u t d ctor
      back call scratch out)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    Core.CheckerFields out.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt out.mem tx.body := by
  let _ := Core.Legacy.caller tx i coin
  have old := (h.decision.memory size bound).source.keepsLegacy size
  exact Core.Legacy.fields limits selected (fun a inside =>
    (h.frame.legacy a inside).trans (old a inside))

/-- The writer reply retains the mapped SignatureHash body and the
same transaction, index and script pointers in callee-saved registers. -/
theorem ModeWritten.continuation
    (h : ModeWritten method tx i coin hash signature key ptr address array v u t d ctor
      back call scratch out) :
    Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash out.mem ∧
    UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size ∧
    out.regs 15 = transaction ∧ out.regs 14 = word i ∧ out.regs 3 = scriptCode ∧
    out.regs 13 = writerContext ∧ out.regs 5 = payMask method ∧
    out.fsBase = 0x6000 ∧ out.directionFlag = false := by
  obtain ⟨script, _, idx, _⟩ := h.decision.arguments
  obtain ⟨a, b, _, c, e, f⟩ := h.writer.kept
  obtain ⟨bx, index, body, mask⟩ := h.version.kept
  obtain ⟨mapped, ex⟩ := h.decision.entry.text
  have start := Eval.preserve h.decision.choice.path mapped ex
  exact ⟨Scan.Framed.mapped h.frame (Eval.Payload.textAway
    (writable (by decide) (by decide)) ex) start, ex,
    f.trans body, e.trans (index.trans idx), a.trans (bx.trans script),
    c.trans h.version.receiver.2, b.trans mask, h.writer.thread⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
