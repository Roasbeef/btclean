import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestSource

/-!
  # The two checked Finalize sites

  Both calls use the original destination and writer. Only the
  first call clears the result buffer.

  Checked claims:
  * The first digest and its hash are based on the measured bytes.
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

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {one two lock tag : Memory} {replies : Fin 3 → Memory} {ready endRows message : State}

/-- The signing flags and guarded caller are outside all three
regions affected by these calls. -/
theorem ModeOutputSource.digested (h : ModeOutputSource method body i coin m)
    (frame : DigestWrites m heap) :
    ModeOutputSource method body i coin heap := by
  have wr : UserSpan permissions.writable (scratchAt writerLink) 5000 :=
    writable (by decide) (by decide)
  refine ⟨h.limits, h.valid, fun a inside => (frame.caller a inside).trans (h.caller a inside),
    ⟨frame.span.mapped (Eval.Payload.textAway wr h.text.2) h.text.1, h.text.2⟩,
    h.writers.after frame.span wr, h.images.after frame.span wr, ?_, ?_⟩
  · unfold DigestWrites at frame
    simpa (disch := exact separate (by decide) (by decide) (by decide)) only
      [ModeFlags, frame] using h.flags
  unfold DigestWrites at frame
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [frame] using h.guard

/-- The first Finalize takes the measured complete message and
returns its first SHA digest in the selected caller's result buffer. -/
theorem ModeTrailerWritten.firstPass
    (h : ModeTrailerWritten method body i coin hash signature size y s lock tag)
    (scratch : Memory) :
    let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i
      method.toUInt32
    ∃ out, DigestTransfer s out pre (coreAMD64SignatureHashBase + 1072) scratch ∧
      out.pc = coreAMD64SignatureHashBase + 1072 ∧ DigestRegs out ∧
      DigestWrites s.mem out.mem ∧ DigestAt out.mem digestBuffer pre := by
  obtain ⟨code, ex⟩ := h.source.text
  obtain ⟨sp, _, ctx, _, tls, df⟩ := h.regs
  have saved : readLE s.mem (hashSP + 48) 8 = digestBuffer := h.source.flags.2.2.2.1
  obtain ⟨_, call, path, step, dst⟩ :=
    finalizeFirst (f := s.flags) (fs := s.fsBase) code ex sp saved (readable (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← h.pc] at path
  rw [ctx] at step
  have clear := clearDigest_frame s.mem digestBuffer
  have entry := h.source.images.digestEntry ⟨tls, df⟩ ctx path step dst (by decide)
  exact entry.transfer path step
    (h.stream.after clear (separate (by decide) (by decide) (by decide)))
    (fun a n _ _ gap => clear a n gap) scratch

/-- The second Finalize consumes the actual digest bytes submitted
after Reset. -/
theorem ModeOutputSource.secondPass (h : ModeOutputSource method body i coin s.mem)
    (pc : s.pc = coreAMD64SignatureHashBase + 1096) (regs : DigestRegs s)
    (result : s.regs 0 = writerContext) (prior : Core.Sha.Buffered s.mem writerContext bytes)
    (scratch : Memory) :
    ∃ out, DigestTransfer s out bytes (coreAMD64SignatureHashBase + 1107) scratch ∧
      out.pc = coreAMD64SignatureHashBase + 1107 ∧ DigestRegs out ∧
      DigestWrites s.mem out.mem ∧ DigestAt out.mem digestBuffer bytes := by
  obtain ⟨code, ex⟩ := h.text
  obtain ⟨sp, bx, ctx, thread⟩ := regs
  obtain ⟨_, call, path, step, dst⟩ :=
    finalizeSecond (f := s.flags) (fs := s.fsBase) code ex sp
      (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  rw [result, bx] at step
  have entry := h.images.digestEntry thread ctx path step (dst.trans bx) (by decide)
  exact entry.transfer path step prior (fun _ _ _ _ _ => rfl) scratch

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
