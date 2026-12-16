import BtcLean.Impl.ISA.X86.VerifyUnlockOutputWrite
import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputSave

/-!
  # Preserving both output continuations

  The same argument and limits apply at either helper entry.
  The control words above the nested scratch distinguish the rows.

  Checked claims:
  * Every admitted write extends precisely the measured prefix.
  * The nested scratch preserves the saved link and the local script marker.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

open Eval.RowWriter
variable {blank : Bool}

/-- The call preserves the six nonvolatile words, restores the stack
and leaves the updated prefix in the original receiver. -/
theorem ModeRowLive.after {dest link ptr len : Word}
    (h : ModeRowLive method blank body i coin j bytes s)
    (step : AtCall s.mem rowSP s.fsBase s.regs dest link ptr len call)
    (frame : RowFrame call.mem out.mem) (kept : RowPreserved call out)
    (top : out.regs 4 = rowSP) (thread : out.fsBase = 0x6000 ∧ out.directionFlag = false)
    (stream : Core.Sha.Buffered out.mem writerContext data) :
    ModeRowLive method blank body i coin j data out := by
  obtain ⟨_, _, heap, _, _, _, _, a, b, c, d, e, f⟩ := step
  have full : RowFrame s.mem out.mem := by
    refine RowFrame.trans ?_ frame
    rw [heap]
    exact RowFrame.push _ _
  obtain ⟨_, count, ctx, off, txPtr, _⟩ := h.kept
  obtain ⟨ra, rb, rc, rd, re, rf⟩ := kept
  exact ⟨h.active, h.source.after full.outer, h.saved.after full,
    ⟨ra.trans (a.trans h.args.1), rb.trans (b.trans h.args.2)⟩, ⟨top,
    rc.trans (c.trans count), rd.trans (d.trans ctx), by rw [re, e, off],
    rf.trans (f.trans txPtr), thread⟩, fun used =>
      (full _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))).trans (h.marker used), stream⟩

/-- The pushed return preserves the current SHA prefix and leaves a
readable link immediately below the amount. -/
theorem ModeRowLive.push {dest link ptr len : Word}
    (h : ModeRowLive method blank body i coin j bytes s)
    (step : AtCall s.mem rowSP s.fsBase s.regs dest link ptr len call) :
    RowFrame s.mem call.mem ∧ Core.Sha.Buffered call.mem writerContext bytes ∧
      readLE call.mem rowLink 8 = link := by
  rw [step.2.2.1]
  refine ⟨RowFrame.push _ _, h.data.after (base := rowLink) (n := 8) ?_ ?_, ?_⟩
  · exact (show Scan.Framed s.mem (storeLE 8 s.mem rowLink link) rowLink 8 from
      fun _ _ d => d.read_store ..)
  · exact separate (by decide) (by decide) (by decide)
  rw [rowLink, Scan.read_eight]

/-- Every admissible scratch choice extends the exact previous bytes,
preserves the output and restores the local stack pointer. -/
theorem ModeRowLive.write {link ptr len : Word}
    (h : ModeRowLive method blank body i coin j bytes s) (path : CheckedTrace permissions s call)
    (step : AtCall s.mem rowSP s.fsBase s.regs coreAMD64Sha256WriteBase link ptr len call)
    (user : link.toNat < 2 ^ 47)
    (read : UserSpan permissions.readable ptr len.toNat)
    (high : DisjointRead writerContext 104 ptr len.toNat)
    (low : DisjointRead (scratchAt rowLink) 4104 ptr len.toNat)
    (actual : ShaReply.argument call.mem ptr len = data)
    (fits : bytes.length + data.length < 2 ^ 64) (scratch : Memory) :
    ∃ out, RowWrite s out link bytes data scratch ∧ out.pc = link ∧ RowFrame s.mem out.mem ∧
      ModeRowLive method blank body i coin j (bytes ++ data) out := by
  obtain ⟨push, prior, slot⟩ := h.push step
  obtain ⟨code, ex⟩ := h.source.writers.2
  have entry : WriterEntry call rowLink link := by
    obtain ⟨pc, fs, _, top, writer, src, count, _⟩ := step
    obtain ⟨_, _, _, _, _, tls, df⟩ := h.kept
    refine writerEntry (.inr (.inr (.inl rfl))) ⟨pc, Eval.preserve path code ex, ex⟩
      top slot user ⟨fs.trans tls, path.direction.trans df⟩ (writer.trans h.args.2) ?_ ?_ ?_
    · rw [src, count]
      exact read
    · rw [src, count]
      exact high
    rw [src, count]
    exact low
  have slice : ShaReply.argument call.mem (call.regs 6) (call.regs 2) = data := by
    obtain ⟨_, _, _, _, _, src, count, _⟩ := step
    rw [src, count]
    exact actual
  obtain ⟨out, done⟩ := entry.extend prior slice fits scratch
  exact ⟨out, ⟨call, path, done⟩, done.pc, push.trans done.rowFrame,
    h.after step done.rowFrame done.kept done.result.1 done.thread done.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
