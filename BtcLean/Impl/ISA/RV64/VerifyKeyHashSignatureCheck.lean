import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignatureEncodingReturn

/-!
  # The first linked encoding call from RV64 EvalChecksig

  The caller supplies the original signature vector, error address
  and flags. The return value follows from the linked routine on a
  nonempty operand and does not involve any encoding contract.

  Checked claims:
  * callSignatureEncoding takes the real argument registers to the pinned callee.
  * checkSignatureEncoding returns to the helper at +494 with both inputs intact.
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

/-- Core passes the signature, flags and error output from the real
caller and records the link after the encoding call. -/
theorem callSignatureEncoding
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 484, q, m⟩ (fun t =>
      t.pc = coreRV64CheckSignatureEncodingBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 494 ∧
      t.regs 10 = array ∧ t.regs 11 = 0 ∧ t.regs 12 = 0x4000 ∧
      CheckLive array t.regs ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  obtain ⟨top, version, flags, sig, pub, guard, err, result, checker⟩ := live
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, sig, flags, err,
    ⟨top, version, flags, sig, pub, guard, err, result, checker⟩, ⟨rfl, rfl⟩, rfl⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked helper reaches the actual return with one in the
result register and preserves both stack entries and the script code. -/
theorem checkSignatureEncoding (pc : s.pc = coreRV64CheckSignatureEncodingBase)
    (link : s.regs 1 = coreRV64EvalCheckSigBase + 494)
    (arg : s.regs 10 = array) (flags : s.regs 11 = 0) (live : CheckLive array s.regs)
    (memory : CodeMemory hash signature key ptr address array r s.mem)
    (size : hash.length = 20) (pos : 0 < signature.length) (bound : signature.length ≤ 520) :
    Returns permissions s (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 494 ∧ t.regs 10 = 1 ∧ CheckLive array t.regs ∧
      CodeMemory hash signature key ptr address array r t.mem ∧
      Framed s.mem t.mem deleteScratch 336 ∧ GlobalRegs s.regs t.regs) := by
  have mapped := memory.image.mapped size (imageIndex coreRV64CheckSignatureEncodingBase)
    rfl (by decide +kernel)
  have ex := executable .signatureEncoding (by decide +kernel)
  have header := memory.header (encodingInside (signatureSpills_first _ s.regs))
  obtain ⟨a, path, loc, regs, mem⟩ :=
    signatureEncoding mapped ex live.1 flags (arg.symm ▸ header) pos bound
      (memory.image.field size rfl (by decide)) memory.guard
  rw [← pc] at path
  have frame : Framed s.mem a.mem deleteScratch 336 :=
    mem.symm ▸ encodingInside (signatureSpills_frame _ s.regs)
  obtain ⟨pre, t, trace, decoded, step, site, keep, ok, same⟩ :=
    returnSignatureEncoding (path.mapped mapped ex.2) ex regs
      (mem.symm ▸ signatureSpills_words _ s.regs) live.1 (by rw [link]; decide)
      (memory.after frame size).guard
  rw [← loc] at trace
  rw [← same] at frame
  exact ⟨pre, t, path.trans trace, decoded, step, site.trans link, ok, live.restored keep,
    memory.after frame size, frame, GlobalRegs.of_restored keep⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
