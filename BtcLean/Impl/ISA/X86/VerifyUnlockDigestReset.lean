import BtcLean.Impl.ISA.X86.VerifyUnlockDigestTransfer

/-!
  # The real Reset between the two SHA passes

    Reset reloads both original IV halves and clears the count. Its
  separate guard save and the nested return address leave the first
  digest available as the next input.

  Checked claims:
  * The linked method restores the writer to the independent initial state.
  * RAX points at that receiver and RBX still points at the complete first digest.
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

/-- Only the receiver and the guard save can change in Reset. -/
theorem resetWrites (m : Memory) (guard : Word) :
    DigestWrites m (Eval.Hash.initialized m writerContext (writerLink - 16) guard) := by
  intro a n low ctx _
  exact Eval.Hash.initializedRead ctx (low.storeField 4080 8 (by decide))

/-- The previous result survives Reset's guard save and IV stores. -/
theorem DigestAt.reset (h : DigestAt m digestBuffer bytes) (guard : Word) :
    DigestAt (Eval.Hash.initialized m writerContext (writerLink - 16) guard)
      digestBuffer bytes := by
  have push : Scan.Framed m (storeLE 8 m (writerLink - 16) (readLE m guard 8))
      (writerLink - 16) 8 := fun _ _ gap => gap.read_store ..
  exact (h.after push (separate (by decide) (by decide) (by decide))).after
    Eval.Hash.initFrame (separate (by decide) (by decide) (by decide))

/-- The first Finalize continuation reaches the linked Reset and its
checked RET reaches the subsequent Write setup. -/
def DigestReset (s out : State) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ call.pc = coreAMD64Sha256ResetBase ∧
    Returns permissions call (· = out)

/-- The linked Reset reads the original IV and returns its receiver
with a zero count, preserving all 32 bytes produced by Finalize. -/
theorem OutputImages.reset (h : OutputImages s.mem)
    (text : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash s.mem ∧
      UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size)
    (pc : s.pc = coreAMD64SignatureHashBase + 1072) (regs : DigestRegs s)
    (iv : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV s.mem)
    (data : DigestAt s.mem digestBuffer bytes) :
    ∃ out, DigestReset s out ∧ out.pc = coreAMD64SignatureHashBase + 1080 ∧
      DigestRegs out ∧ out.regs 0 = writerContext ∧ DigestWrites s.mem out.mem ∧
      DigestAt out.mem digestBuffer bytes ∧ Core.Sha.Initial out.mem writerContext := by
  obtain ⟨code, ex⟩ := h.2.2
  obtain ⟨top, bx, ctx, tls, df⟩ := regs
  obtain ⟨_, call, path, site, fs, mem, sp, saved, writer, obj⟩ :=
    resetCall (f := s.flags) (fs := s.fsBase) text.1 text.2 top
      (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  have push : DigestWrites s.mem call.mem := by rw [mem]; exact .push _ _
  have link : readLE call.mem writerLink 8 = coreAMD64SignatureHashBase + 1080 := by
    rw [mem, writerLink, Scan.read_eight]
  have thread := fs.trans tls
  have dest : call.pc = coreAMD64Sha256ResetBase + 0 := site
  have run := Eval.Hash.returns_reset (f := call.flags) (fs := call.fsBase) (sp := writerLink)
    (Eval.preserve path code ex) ex sp (obj.trans ctx) (push.iv iv)
    (readable (by decide)) (writable (by decide) (by decide))
    (writable (by decide) (by decide)) (readable (by decide)) (readable (by decide))
    (by rw [thread]; exact readable (by decide)) link (by decide)
    (separate (by decide) (by decide) (by decide))
    (by rw [thread]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (by rw [thread]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
  rw [← dest] at run
  obtain ⟨ret, out, bodyPath, decoded, done, next, fsOut, rsp, _, result, rbx, _, r13,
    _, _, _, heap⟩ := run
  refine ⟨out, ⟨call, path, site, ret, out, bodyPath, decoded, done, rfl⟩, next,
    ⟨rsp, rbx.trans (saved.trans bx), r13.trans (writer.trans ctx), fsOut.trans thread,
      (CheckedTrace.direction (bodyPath.tail done)).trans (path.direction.trans df)⟩, result,
    ?_, ?_, ?_⟩
  · rw [heap]
    exact push.trans (resetWrites _ _)
  · rw [heap]
    apply DigestAt.reset
    rw [mem]
    exact data.after (inputLinkFrame _ _).2 (separate (by decide) (by decide) (by decide))
  rw [heap]
  exact (Eval.Hash.initialAt ..).shared

/-- The method-one caller supplies the checked Reset site and loaded IV. -/
theorem OutputSource.reset (h : OutputSource body i coin s.mem)
    (pc : s.pc = coreAMD64SignatureHashBase + 1072) (regs : DigestRegs s)
    (iv : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV s.mem)
    (data : DigestAt s.mem digestBuffer bytes) :
    ∃ out, DigestReset s out ∧ out.pc = coreAMD64SignatureHashBase + 1080 ∧
      DigestRegs out ∧ out.regs 0 = writerContext ∧ DigestWrites s.mem out.mem ∧
      DigestAt out.mem digestBuffer bytes ∧ Core.Sha.Initial out.mem writerContext :=
  h.images.reset h.text pc regs iv data

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
