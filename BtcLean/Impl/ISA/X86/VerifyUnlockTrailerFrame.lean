import BtcLean.Impl.ISA.X86.EvalLegacyTrailer
import BtcLean.Impl.ISA.X86.VerifyUnlockOutputsWritten
import BtcLean.Impl.ISA.Core.LegacyTrailer

/-!
  # Preserving the output caller through the two final writes

    The two stores stay in the same temporary area used for the input
  fields. Reusing those bounds also preserves the measured method,
  selected transaction and destination.

  Checked claims:
  * Both copies keep their original low four bytes after the link push.
  * The sender's receiver and live slots survive these stores.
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
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {offset value link : Word}

/-- The earlier serializer reservation covers both four-byte
temporaries while retaining the output caller and all loaded code. -/
theorem OutputSource.serializer (h : OutputSource body i coin m) (frame : InputFrame m heap) :
    OutputSource body i coin heap := by
  have wr : UserSpan permissions.writable (scratchAt compactLink) 4896 :=
    writable (by decide) (by decide)
  refine ⟨h.limits, h.valid, fun a inside =>
    (keepsInput frame.span a inside).trans (h.caller a inside),
    ⟨frame.span.mapped (Eval.Payload.textAway wr h.text.2) h.text.1, h.text.2⟩,
    h.writers.after frame.span wr, h.images.after frame.span wr,
    h.flags.after (fun a k low _ => frame a k low), ?_⟩
  rw [frame.span _ 8 (separate (by decide) (by decide) (by decide)), h.guard,
    frame.span _ 8 (separate (by decide) (by decide) (by decide))]

/-- Reading the temporary after the call recovers all four low bytes
and the adjacent stack link still holds the measured continuation. -/
theorem trailerRead (step : TrailerCall s.mem hashSP s.fsBase s.regs
    coreAMD64Sha256WriteBase offset value link call) (place : offset = 136 ∨ offset = 128) :
    readLE call.mem (hashSP + offset) 4 = (value.truncate 32).zeroExtend 64 ∧
    readLE call.mem writerLink 8 = link := by
  have gap : DisjointRead (hashSP - 8) 8 (hashSP + offset) 4 := by
    rcases place with rfl | rfl <;> exact separate (by decide) (by decide) (by decide)
  rw [step.2.2.1, trailerMemory, gap.read_store, readWriterWord, writerLink, Scan.read_eight]
  simp [resize]

/-- The temporary and link lie below the SHA receiver, inside the
existing serialization frame. -/
theorem trailerFrame (step : TrailerCall s.mem hashSP s.fsBase s.regs
    coreAMD64Sha256WriteBase offset value link call) (place : offset = 136 ∨ offset = 128) :
    InputFrame s.mem call.mem ∧ Scan.Framed s.mem call.mem writerLink 632 := by
  have change (a : Word) (k : Nat) (push : DisjointRead writerLink 8 a k)
      (copy : DisjointRead (hashSP + offset) 4 a k) : readLE call.mem a k = readLE s.mem a k := by
    rw [step.2.2.1, trailerMemory]
    exact (push.read_store ..).trans (copy.read_store ..)
  constructor
  · intro a k low _ high
    refine change _ _ (low.storeField 4160 8 (by decide)) ?_
    rcases place with rfl | rfl
    · exact high.storeField 64 4 (by decide)
    exact high.storeField 56 4 (by decide)
  intro a k gap
  refine change _ _ (by simpa using gap.storeField 0 8 (by decide)) ?_
  rcases place with rfl | rfl
  · exact gap.storeField 144 4 (by decide)
  exact gap.storeField 136 4 (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
