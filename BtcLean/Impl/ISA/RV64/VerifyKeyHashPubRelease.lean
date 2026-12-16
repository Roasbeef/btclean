import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDispose
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPreserved

/-!
  # The linked RV64 return after signature verification

  The checker releases the signature buffer after both verifier
  outcomes. The actual allocation included the hash method byte.
  The verifier preserved the two header fields read by sized delete.

  Checked claims:
  * The service arguments include the original pointer and allocation size.
  * The checker restores its caller and relays the unchanged result.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (signatureBuffer headers reader)
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Verify (child)

variable {a b c out x y z : State} {n : Nat}

/-- The checker reaches sized delete with the exact signature
allocation, then returns to its original caller with the saved code. -/
def CheckerRelease (n : Nat) (q : Nat → Word) (w out : State) : Prop :=
  ∃ call back, CheckedTrace permissions w call ∧
    call.pc = coreRV64SizedDeleteBase ∧ Text.Mapped call.pc coreRV64SizedDelete call.mem ∧
    TextAccess permissions call.pc coreRV64SizedDelete.size ∧
    call.regs 1 = coreRV64CheckECDSASignatureBase + 366 ∧
    call.regs 2 = deleteFrame ∧ deleteFrame.toNat % 16 = 0 ∧
    call.regs 10 = signatureBuffer ∧ signatureBuffer ≠ 0 ∧ call.regs 11 = word n ∧
    0 < n ∧ n ≤ 520 ∧ call.regs 8 = w.regs 10 ∧ call.mem = w.mem ∧
    respond call = some back ∧ back.pc = call.regs 1 ∧ back.mem = call.mem ∧
    Returns permissions back (· = out) ∧ out.pc = q 1 ∧ GetOp.Restored q out.regs ∧
    out.regs 10 = w.regs 10 ∧ out.mem = w.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After a verifier return the actual pointer and original vector
capacity select sized delete. The final checker return preserves the
result and the verifier's entire output memory. -/
theorem AtPubParse.release (h : AtPubParse key s v t)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (size : hash.length = 20) (pos : 0 < signature.length) (bound : signature.length ≤ 520)
    (top : q 2 = checkFrame) (even : q 1 &&& ~~~1 = q 1)
    (pc : w.pc = coreRV64CheckECDSASignatureBase + 342)
    (restore : GetOp.Restored v.regs w.regs) (writes : PubWrites s.mem w.mem) :
    ∃ out, CheckerRelease signature.length q w out := by
  have image := writes.image start.memory.inputs.image
  have code := image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  have short := start.shorter
  rw [start.locals.2.1] at short
  obtain ⟨first, limit⟩ := writes.bounds short
  obtain ⟨call, path, site, link, arg, len, saved, live, mem⟩ :=
    checkerDispose code ex (h.preserved start.live restore) first limit
  rw [← pc] at path
  obtain ⟨before, out, steps, ret, last, loc, abi, status, same⟩ :=
    checkerDisposed (path.mapped code ex.2) ex live
      (mem.symm ▸ writes.saved start.memory.saved) top even
      (by rw [mem]; exact writes.guard start.memory.inputs.guard)
  rw [← link] at steps
  refine ⟨out, call, ⟨call.regs 1, call.regs, call.mem⟩, path, site, ?_, ?_, link, live.1,
    by decide, arg, by decide, len, pos, bound, saved, mem, VerifySequencePool.atDelete site,
    rfl, rfl, ⟨before, out, steps, ret, last, rfl⟩, loc, abi, status.trans saved, same.trans mem⟩
  · rw [site, mem]
    exact image.mapped size (imageIndex coreRV64SizedDeleteBase) rfl (by decide +kernel)
  · rw [site]
    exact executable .delete (by decide +kernel)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
