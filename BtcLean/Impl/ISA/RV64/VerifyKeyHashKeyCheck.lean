import BtcLean.Impl.ISA.RV64.VerifyKeyHashKeyEncodingReturn

/-!
  # The second linked encoding return on RV64

  The checked pubkey encoding branch reaches the actual return even
  for a malformed key when the encoding flags are all off. ECDSA key
  validation remains in the transaction checker.

  Checked claims:
  * checkKeyEncoding returns one at +508 with all interpreter operands.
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

/-- The flags-off key encoding path returns to the next caller
instruction with one and preserves both original vectors. -/
theorem checkKeyEncoding (pc : s.pc = coreRV64CheckPubKeyEncodingBase)
    (link : s.regs 1 = coreRV64EvalCheckSigBase + 508)
    (flags : s.regs 11 = 0) (live : CheckLive array s.regs)
    (memory : CodeMemory hash signature key ptr address array r s.mem)
    (size : hash.length = 20) :
    Returns permissions s (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 508 ∧ t.regs 10 = 1 ∧ CheckLive array t.regs ∧
      CodeMemory hash signature key ptr address array r t.mem ∧
      Framed s.mem t.mem deleteScratch 336 ∧ GlobalRegs s.regs t.regs) := by
  have mapped := memory.image.mapped size (imageIndex coreRV64CheckPubKeyEncodingBase)
    rfl (by decide +kernel)
  have ex := executable .keyEncoding (by decide +kernel)
  obtain ⟨a, path, loc, stack, cell, ok, keep, mem⟩ :=
    keyEncoding mapped ex live.1 flags (memory.image.field size rfl (by decide)) memory.guard
  rw [← pc] at path
  have frame : Framed s.mem a.mem deleteScratch 336 :=
    mem.symm ▸ keySpills_frame _ s.regs
  have saved : readLE a.mem (checkFrame + -24) 8 = 0xc0ffee ∧
      readLE a.mem (checkFrame + -8) 8 = s.regs 1 := by
    rw [mem]
    simp (disch := decide) only [keySpills, store64, DisjointRead.read_field,
      Scan.read_eight, true_and]
  obtain ⟨pre, t, trace, decoded, step, site, restore, pass, same⟩ :=
    returnKeyEncoding (path.mapped mapped ex.2) ex live.1 (by rw [link]; decide)
      stack cell ok keep saved.1 saved.2 (memory.after frame size).guard
  rw [← loc] at trace
  rw [← same] at frame
  exact ⟨pre, t, path.trans trace, decoded, step, site.trans link, pass, live.restored restore,
    memory.after frame size, frame, GlobalRegs.of_restored restore⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
