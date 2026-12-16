import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerLeave
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerAfter
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubFailed

/-!
  # A zero-length signature body on RV64

  The key is well formed but a push containing only a method byte
  leaves no DER input. Both the parser and its caller return zero
  after the initializer. The proof allows any admitted service state.

  Checked claims:
  * The parser restores every live register of the verifier.
  * The verifier returns zero to the original checker with a bounded frame.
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

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

/-- The restored caller registers still carry the verifier's objects,
context slot and process guard. -/
theorem DerHeld.restored {p : Nat → Word} (h : DerHeld r q) (keep : GetOp.Restored q p) :
    DerHeld r p := by
  obtain ⟨_, sp, gp, tp, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := keep
  simpa only [DerHeld, PubLive, sp, gp, tp, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9,
    s10, s11] using h

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- With an empty body, every admitted initialization leads through both
checked return instructions and reaches the checker with result zero. -/
theorem AtCompact.empty (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (empty : signature.dropLast = [])
    (reply : CompactReply b c) : Returns permissions c (PubFailed s v) := by
  obtain ⟨pc, kept, saved, frame, _⟩ := init.resumed reply
  have after := der.scratch.trans frame.scratch
  have writes := h.writesBelow after
  have image := start.memory.inputs.image
  have guard := start.memory.inputs.guard
  obtain ⟨mapped, ex⟩ := ((writes.image image).pubKey size).2.2
  obtain ⟨_, link, _, _, count, held⟩ := der.entry
  have zeroLen : c.regs 8 = 0 := by rw [kept.2.1, count, empty]; rfl
  obtain ⟨before, next, path, _, step, loc, keep, failed, same⟩ :=
    derEmpty mapped ex kept.1 saved held.1.1 (by rw [link]; decide) (writes.guard guard) zeroLen
  rw [← pc] at path
  exact Returns.prepend (path.tail step) (h.failedReturn image size guard (.inr (loc.trans link))
    failed (held.restored keep).1 (same.symm ▸ after))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
