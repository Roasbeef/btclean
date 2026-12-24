import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyResume
/-!
# The RV64 checker after the hash, for any locking script

The verification of a signature reads the linked image, the
checker's frame, the key copy, the shortened signature and the
digest. It does not read the locking script or the script code.

## Checked claims

* `ScriptImage.guardSlot` reads the pointer to the process guard.
* `CheckerResumed.after` supplies this state from the P2PKH caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Tokenizer (word)
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {script hash signature key : List UInt8} {ptr address array : Word}
  {r q : Nat → Word} {m : Memory} {t : State} {digest : Hash256}

/-- The indirection to the process guard is part of the image. -/
theorem ScriptImage.guardSlot (h : ScriptImage script m) (size : script.length ≤ 10000) :
    readLE m (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 := by
  rw [Tokenizer.Keeps.read h (staticSpan (by decide))]
  exact VerifySequenceFixture.cell size

/-- The checker's state after the hash routine returns, without
the caller's vectors or its script object. -/
structure AfterHash (script signature key : List UInt8) (q : Nat → Word) (digest : Hash256)
    (t : State) : Prop where
  /-- Control is at the checker instruction following the call. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 316
  /-- The stack, platform registers and unspilled words keep their values. -/
  live : CheckerLive q t.regs
  /-- The checker's saved registers are intact. -/
  saved : CheckerSaved q t.mem
  /-- The linked text and data are intact. -/
  image : ScriptImage script t.mem
  /-- The process guard is intact. -/
  guard : readLE t.mem 0x6028 8 = 0xc0ffee
  /-- The local array holds the caller's key. -/
  key : Core.ScriptRange t.mem checkedKey (checkedKey + word key.length) key
  /-- The saved registers name the checker, both local copies, script and result. -/
  locals : t.regs 8 = 0x4800 ∧ t.regs 9 = deleteFrame + 8 ∧
    t.regs 19 = checkFrame + 56 ∧ t.regs 21 = hashResult ∧ t.regs 22 = checkedKey
  /-- The vector start and capacity remain fixed after shortening. -/
  shorter : Core.Output.Holds t.mem (t.regs 9) signatureBuffer
    (signatureBuffer + word signature.length) signature.dropLast
  /-- The ABI returns the expected result buffer. -/
  result : t.regs 10 = hashResult
  /-- Reading the actual result pointer gives the complete digest. -/
  bytes : ShaReply.argument t.mem (t.regs 10) 32 = digest.bytes

/-- The P2PKH caller's state gives the verifier everything it reads. -/
theorem CheckerResumed.after
    (h : CheckerResumed hash signature key ptr address array r q digest t) :
    AfterHash (keyHashScript hash) signature key q digest t :=
  ⟨h.pc, h.live, h.memory.saved, h.memory.inputs.image, h.memory.inputs.guard, h.memory.bytes,
    h.locals, h.shorter, h.result, h.bytes⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
