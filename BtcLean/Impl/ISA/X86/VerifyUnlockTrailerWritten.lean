import BtcLean.Impl.ISA.X86.VerifyUnlockTrailerWrite

/-!
  # All preimage bytes in the x86-64 SHA receiver

    The lock time is the same transaction word selected on entry. The
  later method copy uses the four bytes saved before mode dispatch.
  The two reached SHA arguments together finish the signing stream.

  Checked claims:
  * The checked path appends the exact lock time and original full method.
  * All scratch choices arrive at +1045 with the complete independent preimage.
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

/-- Both final Write replies originate at the reached call states and
leave the receiver ready for the first Finalize. -/
structure TrailerWritten (body : TxBody) (i : Nat) (coin : Coin) (hash signature : List UInt8)
    (size : hash.length = 20) (s out : State) (first second : Memory) : Prop where
  /-- The first return supplies the next caller and its prefix. -/
  path : ∃ lock mid method,
    TrailerWrite s lock mid 136 (readLE s.mem (transaction + 52) 4)
      (coreAMD64SignatureHashBase + 1013)
      (outputBytes body i hash signature size body.outputs.val.length) first ∧
    TrailerWrite mid method out 128 (readLE mid.mem (hashSP + 44) 4)
      (coreAMD64SignatureHashBase + 1045)
      (outputBytes body i hash signature size body.outputs.val.length ++
        ShaReply.argument lock.mem (hashSP + 136) 4) second
  /-- The sender's existing frame bounds both writes. -/
  frame : InputFrame s.mem out.mem
  /-- The original caller and selected transaction are still live. -/
  source : OutputSource body i coin out.mem
  /-- The serializer restored the writer and output count. -/
  regs : OutputRegs out body.outputs.val.length
  /-- The caller resumed at the first Finalize setup. -/
  pc : out.pc = coreAMD64SignatureHashBase + 1045
  /-- The SHA chaining state, partial block and byte count match the full preimage. -/
  stream : Core.Sha.Buffered out.mem writerContext
    (Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1)

/-- The complete row walk yields both remaining arguments in order
and reaches the first Finalize setup with no signing bytes omitted. -/
theorem OutputsWritten.trailer
    (h : OutputsWritten body i coin hash signature size y s first second work)
    (lockScratch methodScratch : Memory) :
    ∃ out, TrailerWritten body i coin hash signature size s out lockScratch methodScratch := by
  have src := h.live.source
  obtain ⟨code, ex⟩ := src.text
  have tx := h.live.regs.2.1
  obtain ⟨_, lock, path, step⟩ :=
    lockTimeCall (f := s.flags) (fs := s.fsBase) code ex h.live.regs.1
      (by rw [tx]; exact readable (by decide)) (writable (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
  rw [← h.pc] at path
  rw [tx] at step
  have head := src.fields.2.toHeaderAt
  have copied : readLE lock.mem (hashSP + 136) 4 = readLE s.mem (transaction + 52) 4 := by
    rw [(trailerRead step (.inl rfl)).1, head.lockTime]
    simp
  have bound : (outputBytes body i hash signature size body.outputs.val.length).length ≤
      2 ^ 24 := Spend.SerializerOutputs.bound src.limits size _
  obtain ⟨mid, a, frame, site, regs, data⟩ :=
    src.submit h.live.regs h.live.stream path step (.inl rfl) (by decide) (by omega) lockScratch
  have saved := src.serializer frame
  obtain ⟨_, method, jump, call⟩ :=
    methodCall (f := mid.flags) (fs := mid.fsBase) saved.text.1 saved.text.2 regs.1
      (readable (by decide)) (writable (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
  rw [← site] at jump
  have full : readLE method.mem (hashSP + 128) 4 = 1 := by
    rw [(trailerRead call (.inr rfl)).1, saved.flags.2.2.1]
    rfl
  obtain ⟨out, b, next, ret, keep, stream⟩ :=
    saved.submit regs data jump call (.inr rfl) (by decide)
      (by rw [List.length_append, ShaReply.argument, List.length_ofFn]
          change _ + 4 + 4 < _
          omega) methodScratch
  refine ⟨out, ⟨lock, mid, method, a, b⟩, frame.trans next, saved.serializer next, keep, ret, ?_⟩
  rw [← head.finish src.valid size copied full]
  exact stream

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
