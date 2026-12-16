import BtcLean.Impl.ISA.X86.VerifyUnlockDigestReset

/-!
  # Reusing the first SHA digest as the second input

    The actual pointer preserved by Reset supplies the next 32 bytes.
  Its receiver comes from Reset's RAX. The same incremental Write
  contract now starts from the checked initial state.

  Checked claims:
  * The Write reads all and only the 32 bytes produced by the first Finalize.
  * Its return to +1096 carries the same receiver in RAX and the result pointer in RBX.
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

/-- The Write in the second SHA pass appends the 32-byte digest
to the actual reset state, under the supplied scratch choice. -/
def DigestWrite (s out : State) (bytes : List UInt8) (scratch : Memory) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧
    WriterReceipt [] (Sha256.sha256 bytes) writerLink
      (coreAMD64SignatureHashBase + 1096) scratch call out

/-- The writer used after Reset touches only its receiver and its
ordinary scratch area below the link. -/
theorem WriterReceipt.digestWrites
    (h : WriterReceipt bytes data writerLink link scratch s out) :
    DigestWrites s.mem out.mem := by
  intro a n low ctx _
  exact h.frame _ _ (by simpa using low.storeField 0 4096 (by decide)) ctx

/-- The call reads the original digest through the preserved RBX.
Every scratch choice returns to +1096 with a 32-byte prefix and
the same writer in RAX. -/
theorem CompactImages.writeDigest (h : CompactImages s.mem)
    (text : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash s.mem ∧
      UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size)
    (pc : s.pc = coreAMD64SignatureHashBase + 1080) (regs : DigestRegs s)
    (result : s.regs 0 = writerContext)
    (data : DigestAt s.mem digestBuffer bytes)
    (init : Core.Sha.Initial s.mem writerContext) (scratch : Memory) :
    ∃ out, DigestWrite s out bytes scratch ∧ out.pc = coreAMD64SignatureHashBase + 1096 ∧
      DigestRegs out ∧ out.regs 0 = writerContext ∧ DigestWrites s.mem out.mem ∧
      Core.Sha.Buffered out.mem writerContext (Sha256.sha256 bytes) := by
  obtain ⟨code, ex⟩ := h.2
  obtain ⟨top, buf, context, tls, df⟩ := regs
  obtain ⟨_, call, path, ⟨site, fs, mem, sp, bx, ctx, obj⟩, src, len⟩ :=
    digestCall (f := s.flags) (fs := s.fsBase) text.1 text.2 top
      (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  have ready : WriterEntry call writerLink (coreAMD64SignatureHashBase + 1096) := by
    refine writerEntry (.inl rfl) ⟨site, Eval.preserve path code ex, ex⟩ sp ?_ (by decide)
      ⟨fs.trans tls, path.direction.trans df⟩ (obj.trans result) ?_ ?_ ?_
    · rw [mem, writerLink, Scan.read_eight]
    all_goals rw [src, buf, len]
    · exact readable (by decide)
    all_goals exact separate (by decide) (by decide) (by decide)
  have push : Scan.Framed s.mem call.mem writerLink 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store ..
  have prior := init.after push (separate (by decide) (by decide) (by decide))
  have actual : ShaReply.argument call.mem (call.regs 6) (call.regs 2) =
      Sha256.sha256 bytes := by
    rw [src, buf, len]
    exact (data.after push (separate (by decide) (by decide) (by decide))).argument
  obtain ⟨out, got⟩ := ready.extend prior.buffered actual
    (by rw [Sha256.sha256_length]; decide) scratch
  obtain ⟨rbx, _, _, writer, _⟩ := got.kept
  have frame : DigestWrites s.mem call.mem := by rw [mem]; exact .push _ _
  exact ⟨out, ⟨call, path, got⟩, got.pc, ⟨got.result.1, rbx.trans (bx.trans buf),
    writer.trans (ctx.trans context), got.thread⟩, got.result.2, frame.trans got.digestWrites,
    got.data⟩

/-- The method-one caller supplies the checked Write and its original receiver. -/
theorem OutputSource.writeDigest (h : OutputSource body i coin s.mem)
    (pc : s.pc = coreAMD64SignatureHashBase + 1080) (regs : DigestRegs s)
    (result : s.regs 0 = writerContext)
    (data : DigestAt s.mem digestBuffer bytes)
    (init : Core.Sha.Initial s.mem writerContext) (scratch : Memory) :
    ∃ out, DigestWrite s out bytes scratch ∧ out.pc = coreAMD64SignatureHashBase + 1096 ∧
      DigestRegs out ∧ out.regs 0 = writerContext ∧ DigestWrites s.mem out.mem ∧
      Core.Sha.Buffered out.mem writerContext (Sha256.sha256 bytes) :=
  h.writers.writeDigest h.text pc regs result data init scratch

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
