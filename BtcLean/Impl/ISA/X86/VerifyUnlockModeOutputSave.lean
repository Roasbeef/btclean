import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputLive

/-!
  # Entering the shared amount writer

  Both the supplied and local object paths have the same writer
  prologue, but different saved returns.

  Checked claims:
  * The reached helper has the measured amount, selected script object,
    guard, counters and earlier prefix.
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

/-- On each permitted row the caller reaches the linked amount
writer with the original field or the substituted amount. -/
theorem ModeOutputPosition.save
    (h : ModeOutputPosition method body i coin hash signature size j s)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (active : j < Core.Legacy.outputCount body i method.toUInt32) :
    let blank := substitutes method i j
    ∃ call y, ModeRowCall method blank s call j (Core.Legacy.outputCount body i method.toUInt32) ∧
      CheckedTrace permissions call y ∧
      y.pc = coreAMD64OutputWriterBase + 37 ∧ y.regs 7 = y.regs 5 ∧ y.regs 2 = 8 ∧
      readLE y.mem rowSP 8 = rowAmount blank s.mem j ∧
      OutputFrame (rowHeap blank s.mem) y.mem ∧
      ModeRowLive method blank body i coin j (modeOutputBytes method body i hash signature size j)
        y := by
  intro blank
  obtain ⟨call, enter⟩ := h.enter regular active
  have invocation := enter
  obtain ⟨slots, value⟩ := enter.slots
  obtain ⟨_, pc, mem, top, context, _, script, ⟨_, _, flag⟩, total, ctx, tx, fs, df⟩ := enter
  have installed := h.live.source.install blank
  have push : OutputFrame (rowHeap blank s.mem) call.mem := by rw [mem]; exact .link _ _
  obtain ⟨code, ex⟩ := (installed.after push).images.1
  obtain ⟨_, y, path, site, tls, heap, sp, bp, bx, len, obj, count, writer, off, ptr⟩ :=
    Eval.RowWriter.save (sp := rowSP) (fs := call.fsBase) (f := call.flags)
      code ex top (writable (by decide) (by decide)) (by rw [fs]; exact readable (by decide))
      (by rw [fs]; exact separate (by decide) (by decide) (by decide))
  rw [← show call.pc = coreAMD64OutputWriterBase + 0 from pc] at path
  have frame : Scan.Framed call.mem y.mem rowSP 40 := by rw [heap]; exact rowSavedFrame _
  have outer : OutputFrame (rowHeap blank s.mem) y.mem := by
    apply push.trans
    intro a k low _
    exact frame _ _ (low.storeField 4168 40 (by decide))
  refine ⟨call, y, invocation, path, site, obj.trans bp.symm, len, by rw [heap]; exact value,
    outer, active.trans_le (Core.Legacy.outputCount_valid regular), installed.after outer,
    by rw [heap]; exact slots, ⟨bx.trans script, bp.trans context⟩, ⟨sp, count.trans total,
      writer.trans ctx, by rw [off, flag], ptr.trans tx, tls.trans fs, path.direction.trans df⟩,
    ?_, ?_⟩
  · intro used
    rw [outer _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), used]
    exact (blankObject_fields _).2
  have initial := h.live.stream.after (rowHeap_local s.mem blank)
    (separate (by decide) (by decide) (by decide))
  have stream := initial.after
    (inputLinkFrame (rowHeap blank s.mem) (coreAMD64SignatureHashBase + rowResume blank)).2
    (separate (by decide) (by decide) (by decide))
  change call.mem = storeLE 8 (rowHeap blank s.mem) writerLink
    (coreAMD64SignatureHashBase + rowResume blank) at mem
  rw [← mem] at stream
  exact stream.after frame
    (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
