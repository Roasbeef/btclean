import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66KeyCall

/-!
  # RV64 success through both encoding gates

  Neither call writes the status on this path. The checker still
  has to verify the supplied signature.

  Checked claims:
  * Both encoding returns leave the original script and two input vectors intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}
open VerifyWitness (sp)
open Verify (child)

variable {u v : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A successful signature encoding check leads to one real key
encoding call. The original signature decision is still open. -/
structure Accepted (flags : Flags) (hash xs key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (s t : State) : Prop where
  /-- The caller checks the signature first and then the key using the same flags. -/
  path : ∃ a b, Called flags hash xs key ptr address array r s a ∧
    a.regs 10 = 1 ∧ CheckedTrace permissions a b ∧
    b.pc = coreRV64CheckPubKeyEncodingBase ∧ b.regs 1 = coreRV64EvalCheckSigBase + 508 ∧
    b.regs 10 = array + 24 ∧ b.regs 11 = argument flags ∧
    b.regs 12 = checkFrame + 20 ∧ b.regs 13 = 0x4000 ∧
    Returns permissions b (· = t) ∧ t.pc = b.regs 1
  /-- The public key gate has returned. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 508
  /-- The public key gate reports success. -/
  ok : t.regs 10 = 1
  /-- The flag word and stack arguments are unchanged. -/
  args : Arguments flags array t.regs
  /-- Both calls preserve the platform registers. -/
  globals : GlobalRegs s.regs t.regs
  /-- Neither call updates the status on success. -/
  writes : Framed s.mem t.mem deleteScratch 336
  /-- Both vectors and the script code are present at the return. -/
  memory : CodeMemory hash xs key ptr address array r t.mem

/-- If encoding succeeded, EvalChecksig reaches the test of the
second successful return with the two original vector arguments. -/
theorem Called.accept (h : Called flags hash xs key ptr address array r s t)
    (size : hash.length = 20) (ok : allowed flags xs = true) :
    ∃ u, Accepted flags hash xs key ptr address array r s u := by
  have pass : t.regs 10 = 1 := by rw [h.value, ok]; rfl
  have code := h.memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨b, next, pub, link, keyArg, mode, version, status, regs, first, same⟩ :=
    callKey code (executable .checkSig (by decide +kernel)) h.args pass
  rw [← h.pc] at next
  obtain ⟨pre, u, steps, ret, jump, dest, one, state, inputs, localFrame, second⟩ :=
    keyReturned pub link mode regs (same.symm ▸ h.memory) size
  obtain ⟨heap, write, mem⟩ := h.writes
  rw [ok] at mem
  change t.mem = heap at mem
  rw [← mem] at write
  rw [same] at localFrame
  exact ⟨u, ⟨t, b, h, pass, next, pub, link, keyArg, mode, version, status,
    ⟨pre, u, steps, ret, jump, rfl⟩, dest.trans link.symm⟩, dest, one, state,
    (h.globals.trans first).trans second, deleteFrames write localFrame, inputs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
