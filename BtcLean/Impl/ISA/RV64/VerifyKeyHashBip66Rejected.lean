import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Failure

/-!
  # Returning SIG_DER to RV64 EvalScript

  The early error returns to the outer interpreter before the key
  encoder or the signature checker.

  Checked claims:
  * The measured CHECKSIG failure preserves the signature encoding error and operands.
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

/-- SIG_DER is a CHECKSIG failure. Its return carries zero, the
original register file up to volatile registers, and status 23.
The live code and operands are unchanged. -/
structure Rejected (flags : Flags) (hash xs key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (s u : State) : Prop where
  /-- The status is produced by the signature call before the outer return. -/
  path : ∃ t, Called flags hash xs key ptr address array r s t ∧ t.regs 10 = 0 ∧
    Returns permissions t (· = u) ∧ u.mem = t.mem
  /-- The independent encoding check reports the DER error. -/
  reason : BtcLean.Script.Interpreter.checkSignatureEncoding flags xs = .error .sigDer
  /-- Execution returns to the caller of EvalChecksig. -/
  pc : u.pc = r 1
  /-- The helper restores every preserved register. -/
  restored : GetOp.Restored r u.regs
  /-- The return register signals failure. -/
  failed : u.regs 10 = 0
  /-- The caller's status slot holds SIG_DER. -/
  status : (readLE u.mem 0x4000 4).truncate 32 = 23
  /-- Only nested scratch and the status word have changed. -/
  writes : ∃ heap, Framed s.mem heap deleteScratch 336 ∧ u.mem = storeLE 4 heap 0x4000 23
  /-- The two original operands and script code are intact. -/
  memory : CodeMemory hash xs key ptr address array r u.mem

/-- A failed encoding test retires the enclosing CHECKSIG return
with the same four-byte error produced by CheckSignatureEncoding. -/
theorem Called.reject (h : Called flags hash xs key ptr address array r s t)
    (top : r 2 = child sp) (even : r 1 &&& ~~~1 = r 1) (fixed : GlobalRegs r s.regs)
    (size : hash.length = 20) (bad : allowed flags xs = false) :
    ∃ u, Rejected flags hash xs key ptr address array r s u := by
  have reason : BtcLean.Script.Interpreter.checkSignatureEncoding flags xs =
      .error .sigDer := by
    rw [rule_result, bad]
    rfl
  obtain ⟨_, zero, status⟩ := h.answer.resolve_left (by simp [reason])
  have code := h.memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have bound : (Spend.keyHashCode hash xs).length ≤ 25 := by
    rw [Spend.keyHashCode_length size]
    split <;> decide
  obtain ⟨stack, _, _, _, _, guard, _⟩ := h.args
  obtain ⟨pre, u, path, ret, step, site, keep, fail, mem⟩ :=
    rejectEncoding code (executable .checkSig (by decide +kernel))
      top even zero stack guard (fixed.trans h.globals) h.memory.saved h.memory.length
      bound h.memory.guard
  rw [← h.pc] at path
  obtain ⟨heap, writes, last⟩ := h.writes
  rw [bad] at last
  exact ⟨u, ⟨t, h, zero, ⟨pre, u, path, ret, step, rfl⟩, mem⟩, reason, site, keep, fail,
    mem.symm ▸ status, ⟨heap, writes, mem.trans last⟩, mem.symm ▸ h.memory⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
