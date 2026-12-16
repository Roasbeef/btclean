import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingKey

/-!
  # The two actual encoding calls and their common memory effect

  Each call starts on the previous call's continuation. Both may
  write below the caller's stack pointer. Their combined effect
  excludes the script, the live payloads and the saved checker.

  Checked claims:
  * The reached branch includes both encoding calls and two returns.
  * Caller storage and the six nonvolatile registers survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both linked encoding calls run in order for the same original
matching key and the complete signature, including its hash type. -/
structure BothChecks (hash signature key : List UInt8) (ptr address array buffer : Word)
    (v u last out first result : State) : Prop where
  /-- The actual deletion and release are on the same path. -/
  prior : ∃ s t done, AtEncoding hash signature key ptr address array buffer
    v u last s t done out first
  /-- Signature success at +662 leads to the second call and success at +685. -/
  path : ∃ sigEntry signed keyEntry, Encoded coreAMD64CheckSignatureEncodingBase
    (coreAMD64EvalCheckSigBase + 662) array first sigEntry signed ∧
    sigEntry.regs 2 = registers 9 ∧ Encoded coreAMD64CheckPubKeyEncodingBase
      (coreAMD64EvalCheckSigBase + 685) (array + 24) signed keyEntry result ∧
      keyEntry.regs 2 = helperSP + 44 ∧ keyEntry.regs 1 = registers 9

/-- The complete pair of calls follows from the measured signature
and the original caller, with no encoding result as a premise. -/
theorem AtEncoding.both
    (h : AtEncoding hash signature key ptr address array buffer v u last s t done out first)
    (size : hash.length = 20) (pos : 0 < signature.length) (limit : signature.length ≤ 520) :
    ∃ result, BothChecks hash signature key ptr address array buffer v u last out first result := by
  obtain ⟨sigEntry, signed, sig, status⟩ := h.checkedSignature size pos limit
  obtain ⟨keyEntry, call, ver, err, code⟩ := h.callKey sig size
  obtain ⟨result, pub⟩ := call.checkedKey code
  exact ⟨result, ⟨s, t, done, h⟩, ⟨sigEntry, signed, keyEntry, sig, status, pub, ver, err⟩⟩

/-- Only the nested stack interval and the four-byte free spill
can change after the FindAndDelete return. -/
theorem BothChecks.reads
    (h : BothChecks hash signature key ptr address array buffer v u last out first result) :
    EncodingReads out.mem result.mem := by
  obtain ⟨_, _, _, prior⟩ := h.prior
  obtain ⟨_, _, _, sig, _, pub, _⟩ := h.path
  intro a k gap spill
  have safe : DisjointRead findSP 192 a k := gap.storeField 96 192 (by decide)
  exact (pub.reads _ _ safe).trans ((sig.reads _ _ safe).trans (prior.reads a k gap spill))

/-- Both checked returns restore the caller's registers and stack
and leave the successful result in EAX at +685. -/
theorem BothChecks.state
    (h : BothChecks hash signature key ptr address array buffer v u last out first result) :
    result.pc = coreAMD64EvalCheckSigBase + 685 ∧ result.regs 0 = 1 ∧
      result.regs 4 = helperSP ∧ result.fsBase = 0x6000 ∧ result.directionFlag = false ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → result.regs j = last.regs j := by
  obtain ⟨_, _, _, prior⟩ := h.prior
  obtain ⟨_, _, _, sig, _, pub, _⟩ := h.path
  exact ⟨pub.next, pub.success, pub.frame.1, pub.frame.2.1, pub.frame.2.2, fun j hj =>
    (pub.kept j hj).trans ((sig.kept j hj).trans (prior.saved j hj))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
