import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Preserved

/-!
  # The RV64 encoding result on the actual interpreter stack

  The vector, loaded helper, guard and global cell all come from the
  same memory as the two script entries.

  Checked claims:
  * On either result the checker returns to EvalChecksig with both entries intact.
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

/-- The two real stack entries supply the signature header and
payload to the checked call. The measured return recovers both
entries and the same script code on either answer. -/
theorem check (pc : s.pc = coreRV64CheckSignatureEncodingBase)
    (link : s.regs 1 = coreRV64EvalCheckSigBase + 494) (top : s.regs 2 = checkFrame)
    (arg : s.regs 10 = array) (mode : s.regs 11 = argument flags)
    (status : s.regs 12 = 0x4000)
    (memory : CodeMemory hash xs key ptr address array r s.mem)
    (size : hash.length = 20) (bound : xs.length ≤ 520) :
    Returns permissions s (fun t =>
      Returned flags xs s.regs s.mem t ∧ t.pc = coreRV64EvalCheckSigBase + 494 ∧
      CodeMemory hash xs key ptr address array r t.mem) := by
  obtain ⟨caller, image⟩ := loaded memory.image size
  have header := memory.header (encodingInside (signatureSpills_first _ s.regs))
  have source := payloadInput memory.store bound
  have entry := returns_encoding caller image top mode status (arg.symm ▸ header)
    (fun _ => source) bound (memory.image.field size rfl (by decide)) memory.guard
    (by rw [link]; decide)
  rw [← pc] at entry
  obtain ⟨pre, t, path, ret, final, answer⟩ := entry
  exact ⟨pre, t, path, ret, final, answer, answer.1.trans link, preserved memory size answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
