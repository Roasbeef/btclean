import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputPayload
import BtcLean.Impl.ISA.X86.EvalLegacyModeBlankNext

/-!
  # The effective output writer return

  The local inline marker survives the writer. Both returns consume
  the saved guard and resume the same output index.

  Checked claims:
  * The measured branch link and original displacement determine the next position.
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

/-- The original count, current index, SINGLE flag and branch-specific
link are restored from the live output frame. -/
theorem ModeRowLive.leave (h : ModeRowLive method blank body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 78) :
    ∃ out, Returns permissions s (· = out) ∧
      out.pc = coreAMD64SignatureHashBase + rowResume blank ∧
      out.mem = s.mem ∧
        OutputRegs out (Core.Legacy.outputCount body i method.toUInt32) ∧
        ModeRowRegs method out j := by
  obtain ⟨code, ex⟩ := h.source.images.1
  obtain ⟨guard, idx, pos, link⟩ := h.saved
  obtain ⟨top, count, ctx, off, tx, fs, df⟩ := h.kept
  obtain ⟨ret, out, path, decoded, done, site, mem, tls, sp, bx, bp, total, obj, flag, ptr⟩ :=
    Eval.RowWriter.leave (fs := s.fsBase) (f := s.flags) code ex top (readable (by decide))
      (by rw [fs]; exact readable (by decide)) (by rw [fs]; exact guard)
      (by rw [link]; cases blank <;> decide)
  rw [← pc] at path
  exact ⟨out, ⟨ret, out, path, decoded, done, rfl⟩, site.trans link, mem,
    ⟨sp, ptr.trans tx, obj.trans ctx, total.trans count, tls.trans fs,
      (CheckedTrace.direction (path.tail done)).trans df⟩,
    bx.trans idx, bp.trans pos, by rw [flag, off]⟩

/-- The output writer returns to the actual loop increment and then
either reaches the next output choice or dispatches to the lock time. -/
theorem ModeRowLive.advance
    (h : ModeRowLive method blank body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 78)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (active : j < Core.Legacy.outputCount body i method.toUInt32)
    (complete : bytes = modeOutputBytes method body i hash signature size (j + 1)) :
    ∃ back out, Returns permissions s (· = back) ∧
      back.pc = coreAMD64SignatureHashBase + rowResume blank ∧
      CheckedTrace permissions back out ∧
      out.mem = s.mem ∧
      ModeOutputPosition method body i coin hash signature size (j + 1) out := by
  obtain ⟨back, ret, site, mem, ⟨sp, tx, writer, total, tls, df⟩, bx, bp, off⟩ := h.leave pc
  obtain ⟨code, ex⟩ := h.source.text
  rw [← mem] at code
  let n := Core.Legacy.outputCount body i method.toUInt32
  have bound := (Core.Legacy.outputCount_valid regular).trans h.source.limits.outputs
  have run : CheckedArrives permissions back (fun t =>
      t.pc = (if j + 1 = n then coreAMD64SignatureHashBase + 981
        else coreAMD64SignatureHashBase + 2061) ∧
      t.mem = back.mem ∧ t.fsBase = back.fsBase ∧ t.regs 4 = back.regs 4 ∧
      t.regs 15 = back.regs 15 ∧
      t.regs 13 = back.regs 13 ∧
      t.regs 12 = back.regs 12 ∧ t.regs 14 = back.regs 14 ∧
      t.regs 3 = word (j + 1) ∧ t.regs 5 = word (40 * (j + 1))) := by
    cases blank
    · have go := outputNext (fs := back.fsBase) (f := back.flags) code ex bx bp total
        active bound
      rw [← show back.pc = coreAMD64SignatureHashBase + 2089 from site] at go
      exact go
    have go := blankNext (fs := back.fsBase) (f := back.flags) code ex sp
      (by rw [mem]; exact h.marker rfl) (readable (by decide)) bx bp total active bound
    rw [← show back.pc = coreAMD64SignatureHashBase + 2031 from site] at go
    exact go
  obtain ⟨_, out, path, next, heap, fs, top, ptr, ctx, count, flag, idx, pos⟩ := run
  have same := heap.trans mem
  refine ⟨back, out, ret, site, path, same, ⟨same.symm ▸ h.source, ⟨top.trans sp, ptr.trans tx,
    ctx.trans writer, fun _ => count.trans total, fs.trans tls,
      path.direction.trans df⟩, ?_⟩, ?_⟩
  · rw [same, ← complete]
    exact h.data
  split_ifs at next ⊢
  · exact next
  exact ⟨next, idx, pos, by rw [flag, off]⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
