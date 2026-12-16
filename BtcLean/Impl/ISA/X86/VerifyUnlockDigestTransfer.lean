import BtcLean.Impl.ISA.X86.VerifyUnlockDigestReceipt

/-!
  # Both checked Finalize transfers

    Only the first call clears the destination. Both read the original
  receiver after the caller pushes the corresponding link.

  Checked claims:
  * The first Finalize consumes the complete legacy signing preimage.
  * The second Finalize consumes the Write result in RAX and reuses the same destination.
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

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

/-- The checked sender and its admitted Finalize response share the
exact same call state. -/
def DigestTransfer (s out : State) (bytes : List UInt8) (link : Word)
    (scratch : Memory) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ DigestReceipt bytes link scratch call out

/-- Pushing the actual link preserves both the receiver and the live
caller before invoking Finalize. -/
theorem DigestEntry.transfer (entry : DigestEntry call link)
    (path : CheckedTrace permissions s call)
    (step : DigestCall m hashSP s.fsBase s.regs coreAMD64Sha256FinalizeBase
      link writerContext digestBuffer call)
    (prior : Core.Sha.Buffered m writerContext bytes) (before : DigestWrites s.mem m)
    (scratch : Memory) :
    ∃ out, DigestTransfer s out bytes link scratch ∧ out.pc = link ∧ DigestRegs out ∧
      DigestWrites s.mem out.mem ∧ DigestAt out.mem digestBuffer bytes := by
  have push : DigestWrites m call.mem := by rw [step.2.2.1]; exact .push _ _
  have stream : Core.Sha.Buffered call.mem writerContext bytes := by
    rw [step.2.2.1]
    exact prior.after (inputLinkFrame _ _).2 (separate (by decide) (by decide) (by decide))
  obtain ⟨out, receipt⟩ := entry.finalize stream scratch
  exact ⟨out, ⟨call, path, receipt⟩, receipt.pc, receipt.regs,
    (before.trans push).trans receipt.frame, receipt.digest⟩

/-- The measured method-one call reaches Finalize with the original receiver. -/
theorem OutputSource.finalize (h : OutputSource body i coin s.mem)
    (thread : s.fsBase = 0x6000 ∧ s.directionFlag = false) (writer : s.regs 13 = writerContext)
    (path : CheckedTrace permissions s call)
    (step : DigestCall m hashSP s.fsBase s.regs coreAMD64Sha256FinalizeBase
      link writerContext digestBuffer call)
    (dst : call.regs 6 = digestBuffer) (user : link.toNat < 2 ^ 47)
    (prior : Core.Sha.Buffered m writerContext bytes) (before : DigestWrites s.mem m)
    (scratch : Memory) :
    ∃ out, DigestTransfer s out bytes link scratch ∧ out.pc = link ∧ DigestRegs out ∧
      DigestWrites s.mem out.mem ∧ DigestAt out.mem digestBuffer bytes :=
  (digestEntry h thread writer path step dst user).transfer path step prior before scratch

/-- The first Finalize receives the address stored before mode dispatch,
after both vector stores. The restored RBX points at the digest. -/
theorem TrailerWritten.firstPass
    (h : TrailerWritten body i coin hash signature size y s lock method) (scratch : Memory) :
    let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1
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
  exact h.source.finalize ⟨tls, df⟩ ctx path step dst (by decide)
    (h.stream.after clear (separate (by decide) (by decide) (by decide)))
    (fun a n _ _ gap => clear a n gap) scratch

/-- The second Finalize takes the receiver returned by the measured
Write and leaves the new digest at the original result pointer. -/
theorem OutputSource.secondPass (h : OutputSource body i coin s.mem)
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
  exact h.finalize thread ctx path step (dst.trans bx) (by decide)
    prior (fun _ _ _ _ _ => rfl) scratch

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
