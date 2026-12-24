import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubScratch
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubLeave

/-!
  # Both RV64 parser failures return zero to the checker

  The verifier tests the SEC1 parser result at +124 and the lax
  DER result at +140. Both zero branches go to the same failure
  instruction. The caller sees its link, stack and saved words.

  Checked claims:
  * Either zero result takes the checked branch and finite return.
  * A rejected public key supplies that result for every parser reply.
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
  {script signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

/-- A failed verifier call returns zero at the original checker
continuation with the caller's registers and frame restored. -/
structure PubFailed (s v t : State) : Prop where
  /-- The caller resumes after the linked call. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 342
  /-- Register ten contains the full zero value. -/
  result : t.regs 10 = 0
  /-- The actual verifier caller gets its nonvolatile registers back. -/
  restored : GetOp.Restored v.regs t.regs
  /-- All writes are confined below the checker. -/
  frame : PubWrites s.mem t.mem

private theorem failedBranch
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (a : Word) (site : a = coreRV64PubKeyVerifyBase + 124 ∨ a = coreRV64PubKeyVerifyBase + 140)
    (failed : q 10 = 0) :
    CheckedArrives permissions ⟨a, q, m⟩ (fun t =>
      t.pc = coreRV64PubKeyVerifyBase + 68 ∧ t.regs = q ∧ t.mem = m) := by
  rcases site with rfl | rfl <;> rv_window mapped ex <;>
    rw [failed, ite_eq_left (by decide)] <;> exact ⟨_, .refl, rfl, rfl, rfl⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A zero result at either parser continuation gives a finite
verifier return with no further service call. -/
theorem AtPubParse.failedReturn (h : AtPubParse key s v t)
    (initial : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee)
    (site : w.pc = coreRV64PubKeyVerifyBase + 124 ∨ w.pc = coreRV64PubKeyVerifyBase + 140)
    (failed : w.regs 10 = 0) (live : PubLive v.regs w.regs)
    (after : PubScratch t.mem w.mem) :
    Returns permissions w (PubFailed s v) := by
  have frame := h.writesBelow after
  have saved : PubSaved v.regs t.mem := by rw [h.writes]; exact pubSave_words _ _
  obtain ⟨mapped, ex, _⟩ := (frame.image initial).pubKey size
  obtain ⟨u, branch, pc, regs, mem⟩ := failedBranch mapped ex w.pc site failed
  obtain ⟨before, out, path, ret, step, loc, abi, result, same⟩ :=
    pubFalse mapped ex live (after.saved saved) h.top (by rw [h.link]; decide) (frame.guard guard)
  rw [← pc, ← regs, ← mem] at path
  exact ⟨before, out, branch.trans path, ret, step, loc.trans h.link, result, abi,
    same.symm ▸ frame⟩

/-- If the actual key fails SEC1 parsing, every admitted crypto reply
causes the linked verifier to return zero to the checker. -/
theorem AtPubParse.badKey (h : AtPubParse key s v t)
    (initial : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee)
    (request : PublicRequest key t) (bound : key.length ≤ 65)
    (bad : Spend.keyParses key = false) (reply : PublicReply encode t w) :
    Returns permissions w (PubFailed s v) := by
  have post := request.answer bound reply
  obtain ⟨_, link, _, _, _, _, held⟩ := h.entry
  exact h.failedReturn initial size guard (.inl (post.link.trans link))
    (by rw [post.result, keyCode, bad]; rfl) (held.after post.kept).1 (request.scratch reply)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
