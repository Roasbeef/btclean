import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Dispatch

/-!
  # The RV64 encoding paths through EvalChecksig

  The error path ends at the outer interpreter. The successful
  path reaches the transaction checker before it inspects the key
  or computes a signature digest.

  Checked claims:
  * A DER error returns zero and writes 23 before any ECDSA call.
  * Every encoding success reaches the pinned ECDSA checker with both inputs.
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

/-- A checked dispatch to the original ECDSA method with the two
input items, real checker object and independent encoding success. -/
structure EnteredChecker (flags : Flags) (hash xs key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (s u : State) : Prop where
  /-- The two encoder returns immediately precede the measured dispatch. -/
  path : ∃ t, Accepted flags hash xs key ptr address array r s t ∧
    CheckedTrace permissions t u ∧ u.mem = t.mem ∧ GlobalRegs t.regs u.regs
  /-- The independent encoding check allows this signature. -/
  valid : BtcLean.Script.Interpreter.checkSignatureEncoding flags xs = .ok ()
  /-- The actual virtual method is the pinned ECDSA checker. -/
  pc : u.pc = coreRV64CheckECDSASignatureBase
  /-- The checker receives the original arguments and script code. -/
  args : Inputs flags array u.regs
  /-- Every byte of the checker matches the loaded image. -/
  mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature u.mem
  /-- The full checker image is executable. -/
  access : TextAccess permissions coreRV64CheckECDSASignatureBase
    coreRV64CheckECDSASignature.size
  /-- The script, signature and public key are still in the reached memory. -/
  memory : CodeMemory hash xs key ptr address array r u.mem

/-- The successful encoding path reaches the checked ECDSA method
through the original object and its relocated virtual table. -/
theorem Called.enter (h : Called flags hash xs key ptr address array r s t)
    (size : hash.length = 20) (ok : allowed flags xs = true) :
    ∃ v, EnteredChecker flags hash xs key ptr address array r s v := by
  obtain ⟨u, accepted⟩ := h.accept size ok
  have code := accepted.memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨vptr, method, _⟩ := accepted.memory.image.checker size
  obtain ⟨v, path, pc, args, fixed, mem⟩ :=
    dispatch code (executable .checkSig (by decide +kernel)) accepted.args
      accepted.ok vptr method
  rw [← accepted.pc] at path
  have inputs : CodeMemory hash xs key ptr address array r v.mem :=
    mem.symm ▸ accepted.memory
  exact ⟨v, ⟨u, accepted, path, mem, fixed⟩, by rw [rule_result, ok]; rfl, pc, args,
    inputs.image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
      rfl (by decide +kernel), executable .checkECDSA (by decide +kernel), inputs⟩

/-- From the two live entries at EvalChecksig's first encoding call,
every consensus flag word leads either to the checked ECDSA entry
or to an actual CHECKSIG failure with the independent DER error. -/
theorem checkOrReturn (pc : s.pc = coreRV64EvalCheckSigBase + 484)
    (args : Arguments flags array s.regs)
    (memory : CodeMemory hash xs key ptr address array r s.mem)
    (top : r 2 = child sp) (even : r 1 &&& ~~~1 = r 1) (fixed : GlobalRegs r s.regs)
    (size : hash.length = 20) (bound : xs.length ≤ 520) :
    if allowed flags xs then ∃ t, EnteredChecker flags hash xs key ptr address array r s t
    else ∃ t, Rejected flags hash xs key ptr address array r s t := by
  obtain ⟨t, h⟩ := invoke pc args memory size bound
  split
  · exact h.enter size ‹_›
  exact h.reject top even fixed size (Bool.eq_false_iff.mpr ‹_›)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
