import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxEntry

/-!
  # Malformed lax signatures in the RV64 checker

  Checked claims:
  * A failed field read reaches the checked public-key verifier return with zero.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]
  {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c v w : State}

/-- Every malformed signature reaches both checked returns after an
admitted initialization reply. The parser and verifier both return zero. -/
theorem rejected (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (limit : signature.length ≤ 520)
    (bad : Der.parseLax signature.dropLast = none) (reply : CompactReply b c) :
    Returns permissions c (PubFailed s v) := by
  obtain ⟨linked, pc, held, len, data⟩ := entry init start h der size limit reply
  obtain ⟨u, run, stop, live, zero, same⟩ := failure linked held len data bad
  rw [← pc] at run
  obtain ⟨_, _, saved, frame, _⟩ := init.resumed reply
  obtain ⟨_, link, _, _, _, keep⟩ := der.entry
  have after := der.scratch.trans frame.scratch
  have guard := start.memory.inputs.guard
  obtain ⟨before, next, path, _, step, loc, restored, ret, mem⟩ :=
    derReturn linked.1 linked.2 live saved keep.1.1 (by rw [link]; decide)
      ((h.writesBelow after).guard guard)
  rw [← stop, ← same] at path
  exact Returns.prepend ((run.trans path).tail step)
    (h.failedReturn start.memory.inputs.image size guard (.inr (loc.trans link))
      (ret.trans zero) (keep.restored restored).1 (mem.symm ▸ after))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
