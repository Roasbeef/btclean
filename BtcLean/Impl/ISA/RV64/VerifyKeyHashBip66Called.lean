import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Arguments

/-!
  # The first RV64 EvalChecksig encoding call

  The call starts after script-code cleanup, with the two stack
  entries still owned by EvalScript. The postcondition records
  both the return and the public error field.

  Checked claims:
  * The checked call and return agree with the independent encoding rule.
  * The result retains the argument registers, script code and stack entries.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked call and return connect the original vector and
flag word to the measured register, status word and caller frame. -/
structure Called (flags : Flags) (hash xs key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (s t : State) : Prop where
  /-- Both the executed callee and the value of each ABI argument are recorded. -/
  path : ∃ a, CheckedTrace permissions s a ∧ a.pc = coreRV64CheckSignatureEncodingBase ∧
    a.regs 1 = coreRV64EvalCheckSigBase + 494 ∧ a.regs 10 = array ∧
    a.regs 11 = argument flags ∧ a.regs 12 = 0x4000 ∧ a.mem = s.mem ∧
    Returns permissions a (· = t) ∧ GetOp.Restored a.regs t.regs
  /-- The return reaches the branch on the reported decision. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 494
  /-- The caller observes the independent encoding decision. -/
  answer : Answer flags xs s.mem t
  /-- The integer register holds the exact bit. -/
  value : t.regs 10 = (if allowed flags xs then 1 else 0)
  /-- The saved call arguments and fixed registers survive. -/
  args : Arguments flags array t.regs
  /-- The platform registers are unchanged across the call. -/
  globals : GlobalRegs s.regs t.regs
  /-- Only scratch and the optional error word have changed. -/
  writes : ∃ heap, Framed s.mem heap deleteScratch 336 ∧ t.mem = report heap (allowed flags xs)
  /-- The live script code and both original vectors are still present. -/
  memory : CodeMemory hash xs key ptr address array r t.mem

/-- EvalChecksig calls the linked encoder with the original vector,
flags and error pointer and observes the independent result. -/
theorem invoke (pc : s.pc = coreRV64EvalCheckSigBase + 484)
    (args : Arguments flags array s.regs)
    (memory : CodeMemory hash xs key ptr address array r s.mem)
    (size : hash.length = 20) (bound : xs.length ≤ 520) :
    ∃ t, Called flags hash xs key ptr address array r s t := by
  have mapped := memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨a, path, loc, link, arg, mode, status, live, globals, mem⟩ :=
    call mapped (executable .checkSig (by decide +kernel)) args
  rw [← pc] at path
  obtain ⟨pre, t, steps, ret, last, answer, site, store⟩ :=
    check loc link live.1 arg mode status (mem.symm ▸ memory) size bound
  rw [mem] at answer
  obtain ⟨_, keep, result, value, writes⟩ := answer
  exact ⟨t, ⟨a, path, loc, link, arg, mode, status, mem, ⟨pre, t, steps, ret, last, rfl⟩, keep⟩,
    site, result, value, live.restored keep, globals.trans (.of_restored keep), writes, store⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
