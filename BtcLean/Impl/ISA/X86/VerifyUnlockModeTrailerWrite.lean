import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputsReach
import BtcLean.Impl.ISA.X86.VerifyUnlockTrailerWrite

/-!
  # Submitting both signing fields

  The count register need only be constrained outside NONE.
  The original mode and measured receiver remain live.

  Checked claims:
  * Either final word uses the same guarded writer and preserves the method.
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

variable {offset value link : Word}

/-- The original source and mask survive either trailer response. -/
theorem ModeOutputSource.serializer (h : ModeOutputSource method body i coin m)
    (frame : InputFrame m heap) :
    ModeOutputSource method body i coin heap := by
  have wr : UserSpan permissions.writable (scratchAt compactLink) 4896 :=
    writable (by decide) (by decide)
  refine ⟨h.limits, h.valid, fun a inside =>
    (keepsInput frame.span a inside).trans (h.caller a inside),
    ⟨frame.span.mapped (Eval.Payload.textAway wr h.text.2) h.text.1, h.text.2⟩,
    h.writers.after frame.span wr, h.images.after frame.span wr,
    h.flags.after (fun a k low _ => frame a k low), ?_⟩
  rw [frame.span _ 8 (separate (by decide) (by decide) (by decide)), h.guard,
    frame.span _ 8 (separate (by decide) (by decide) (by decide))]

/-- A checked lock-time or method call appends the actual four-byte
argument and preserves the outer caller's mode-specific registers. -/
theorem ModeOutputSource.submit (h : ModeOutputSource method body i coin s.mem)
    (regs : ModeOutputRegs method s (Core.Legacy.outputCount body i method.toUInt32))
    (stream : Core.Sha.Buffered s.mem writerContext bytes)
    (path : CheckedTrace permissions s call)
    (step : TrailerCall s.mem hashSP s.fsBase s.regs coreAMD64Sha256WriteBase
      offset value link call)
    (place : offset = 136 ∨ offset = 128) (user : link.toNat < 2 ^ 47)
    (fits : bytes.length + 4 < 2 ^ 64) (scratch : Memory) :
    ∃ out, TrailerWrite s call out offset value link bytes scratch ∧
      InputFrame s.mem out.mem ∧ out.pc = link ∧
      ModeOutputRegs method out (Core.Legacy.outputCount body i method.toUInt32) ∧
      Core.Sha.Buffered out.mem writerContext
        (bytes ++ ShaReply.argument call.mem (hashSP + offset) 4) := by
  obtain ⟨code, ex⟩ := h.writers.2
  obtain ⟨_, tx, ctx, total, tls, df⟩ := regs
  obtain ⟨frame, below⟩ := trailerFrame step place
  have slot := (trailerRead step place).2
  have reached := step
  obtain ⟨pc, fs, _, top, ptr, obj, count, receiver, src, len⟩ := step
  have entry : WriterEntry call writerLink link := by
    refine writerEntry (.inl rfl) ⟨pc, Eval.preserve path code ex, ex⟩ top slot user
      ⟨fs.trans tls, path.direction.trans df⟩ (receiver.trans ctx) ?_ ?_ ?_
    all_goals rw [src, len]
    · rcases place with rfl | rfl <;> exact readable (by decide)
    all_goals rcases place with rfl | rfl <;> exact separate (by decide) (by decide) (by decide)
  have prior := stream.after below (separate (by decide) (by decide) (by decide))
  have slice : ShaReply.argument call.mem (call.regs 6) (call.regs 2) =
      ShaReply.argument call.mem (hashSP + offset) 4 := by rw [src, len]
  obtain ⟨out, done⟩ := entry.extend prior slice
    (by rw [ShaReply.argument, List.length_ofFn]; exact fits) scratch
  obtain ⟨_, _, n, writer, _, origin⟩ := done.kept
  exact ⟨out, ⟨path, reached, done⟩, frame.trans done.inputFrame, done.pc,
    ⟨done.result.1, origin.trans (ptr.trans tx), writer.trans (obj.trans ctx),
      fun someOutputs => n.trans (count.trans (total someOutputs)), done.thread⟩, done.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
