import BtcLean.Impl.ISA.RV64.VerifyKeyHashKeyCheck

/-!
  # Both linked RV64 encoding checks

  The original signature and key define both vector addresses. Each
  callee returns through its own checked link. The two success bits
  only allow dispatch to the transaction checker.

  Checked claims:
  * AtEncoding.check proves both actual calls and returns with the same arguments.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Two real encoding calls have accepted the form of these vectors
with strict encoding flags disabled. The signature verdict remains open. -/
structure Encoded (hash signature key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (s t : State) : Prop where
  /-- The complete path records each linked entry, vector argument,
  flag word, reference and actual return. -/
  path : ∃ a back b, CheckedTrace permissions s a ∧
    a.pc = coreRV64CheckSignatureEncodingBase ∧ a.regs 1 = coreRV64EvalCheckSigBase + 494 ∧
    a.regs 10 = array ∧ a.regs 11 = 0 ∧ a.regs 12 = 0x4000 ∧
    Returns permissions a (· = back) ∧ back.pc = a.regs 1 ∧ back.regs 10 = 1 ∧
    CheckedTrace permissions back b ∧ b.pc = coreRV64CheckPubKeyEncodingBase ∧
    b.regs 1 = coreRV64EvalCheckSigBase + 508 ∧ b.regs 10 = array + 24 ∧
    b.regs 11 = 0 ∧ b.regs 12 = checkFrame + 20 ∧ b.regs 13 = 0x4000 ∧
    Returns permissions b (· = t) ∧ t.pc = b.regs 1
  /-- The helper is ready to test the second result. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 508
  /-- The key encoding function has returned one. -/
  ok : t.regs 10 = 1
  /-- The nonvolatile arguments retain their caller values. -/
  live : CheckLive array t.regs
  /-- Both encoding calls leave gp and tp intact. -/
  globals : GlobalRegs s.regs t.regs
  /-- Both callees write only in the nested frame. -/
  frame : Framed s.mem t.mem deleteScratch 336
  /-- The two vectors and script code are still present. -/
  memory : CodeMemory hash signature key ptr address array r t.mem

/-- Both calls return true and leave the actual script code and
original vectors available for the linked ECDSA checker. -/
theorem AtEncoding.check (h : AtEncoding hash signature key ptr address array s t u)
    (size : hash.length = 20) (pos : 0 < signature.length) (bound : signature.length ≤ 520) :
    ∃ v, Encoded hash signature key ptr address array t.regs u v := by
  have ex := executable .checkSig (by decide +kernel)
  have code := h.memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨a, path, sig, ra, arg, flags, err, live, first, mem⟩ :=
    callSignatureEncoding code ex h.live
  rw [← h.pc] at path
  obtain ⟨p, back, run, decoded, last, pc, ok, hold, memory, frame, second⟩ :=
    checkSignatureEncoding sig ra arg flags live (mem.symm ▸ h.memory) size pos bound
  have current := memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨b, next, pub, link, keyArg, zero, version, status, regs, third, same⟩ :=
    callKeyEncoding current ex hold ok
  rw [← pc] at next
  obtain ⟨q, v, steps, ret, jump, dest, one, state, inputs, localFrame, fourth⟩ :=
    checkKeyEncoding pub link zero regs (same.symm ▸ memory) size
  rw [mem] at frame
  rw [same] at localFrame
  exact ⟨v, ⟨a, back, b, path, sig, ra, arg, flags, err, ⟨p, back, run, decoded, last, rfl⟩,
    pc.trans ra.symm, ok, next, pub, link, keyArg, zero, version, status,
    ⟨q, v, steps, ret, jump, rfl⟩, dest.trans link.symm⟩, dest, one, state,
    ((first.trans second).trans third).trans fourth, deleteFrames frame localFrame, inputs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
