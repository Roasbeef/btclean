import BtcLean.Impl.ISA.X86.VerifyUnlockTrailerFrame

/-!
  # The final x86-64 Write replies

    The same linked entry and 4096-byte scratch allowance serve both
  four-byte copies. The appended bytes come directly from the reached
  call memory before its response.

  Checked claims:
  * Either final copy reaches a permitted SHA entry and appends its measured bytes.
  * Each scratch choice preserves the receiver pointer and original caller.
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

/-- The sender runs to the pinned writer and receives the reply from
that state using the actual source address and four-byte length. -/
def TrailerWrite (s call out : State) (offset value link : Word) (bytes : List UInt8)
    (scratch : Memory) : Prop :=
  CheckedTrace permissions s call ∧
    TrailerCall s.mem hashSP s.fsBase s.regs coreAMD64Sha256WriteBase offset value link call ∧
    WriterReceipt bytes (ShaReply.argument call.mem (hashSP + offset) 4)
      writerLink link scratch call out

/-- The actual four bytes extend the receiver in place. The return
restores the serializer registers and all reads protected by its frame. -/
theorem OutputSource.submit (h : OutputSource body i coin s.mem)
    (regs : OutputRegs s body.outputs.val.length)
    (stream : Core.Sha.Buffered s.mem writerContext bytes)
    (path : CheckedTrace permissions s call)
    (step : TrailerCall s.mem hashSP s.fsBase s.regs coreAMD64Sha256WriteBase
      offset value link call)
    (place : offset = 136 ∨ offset = 128) (user : link.toNat < 2 ^ 47)
    (fits : bytes.length + 4 < 2 ^ 64) (scratch : Memory) :
    ∃ out, TrailerWrite s call out offset value link bytes scratch ∧
      InputFrame s.mem out.mem ∧ out.pc = link ∧ OutputRegs out body.outputs.val.length ∧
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
      n.trans (count.trans total), done.thread⟩, done.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
