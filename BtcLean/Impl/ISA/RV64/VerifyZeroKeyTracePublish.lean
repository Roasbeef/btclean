import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceDigest

/-!
  # The empty digest and locking commitment in one RV64 trace

  The duplicate has no payload. The allocation at the digest site
  uses slot two, and all other requests keep the old service replies.

  Checked claims:
  * A single allocator supplies the digest and literal slots. Both
    copies and the reader release occur on this path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v w z out call back result : State} {sig hash xs : List UInt8}
  {signature : Script.Token} {flags : Script.Flags}

/-- The original allocation and both checked intervals remain on the
same trace at every allocation link other than the digest request. -/
theorem ZeroKeyTrace.otherAlloc {keep : Word → Prop} {link top size ptr : Word}
    (h : Eval.Numeric.ViaNew permissions keep VerifySequencePool.respond
      coreRV64OperatorNewBase link top size ptr s t)
    (other : link ≠ coreRV64EvalScriptBase + 1912) : ZeroKeyTrace s t := by
  obtain ⟨_, _, run, pc, _, _, _, ra, _, reply, _, _, tail⟩ := h
  exact .trans (.block run) (.trans (.pool (.inl pc)
    (zeroKeyReply_of_link (by rw [ra]; exact other) reply)) (.block tail))

/-- The original memmove response also belongs to the common pool. -/
theorem ZeroKeyTrace.otherMove {keep : Word → Prop} {link top src dst : Word} {n : Nat}
    (h : Memmove.Via permissions keep VerifySequencePool.respond 0x5300
      link top src dst n s t) : ZeroKeyTrace s t := by
  obtain ⟨_, run, request, _, _, _, _, reply, _⟩ := h
  have site := request.1
  exact .trans (.block run) (.pool (.inr (.inr (.inr site)))
    (zeroKeyReply_of_pc (by rw [site]; decide) reply))

/-- Publishing the empty digest drops the null duplicate, allocates its
replacement, copies the digest and releases the reader. -/
theorem ZeroKeyPublished.trace (h : ZeroKeyPublished flags hash xs s t out w) :
    ZeroKeyTrace out w := by
  obtain ⟨_, stacked, continued⟩ := h.path
  obtain ⟨u, copied, release⟩ := stacked.1
  obtain ⟨b, _, alloc, next, _, _, move, _⟩ := copied
  obtain ⟨_, _, _, _, drop, run, pc, _, _, _, _, _, _, reply, _⟩ := alloc
  have first : ZeroKeyTrace out b :=
    .trans (.block (drop.1.trans run)) (.pool (.inl pc) reply)
  obtain ⟨_, _, start, site, _, _, _, _, _, _, _, _, _, back, _, tail, _⟩ := release
  have second : ZeroKeyTrace b u := .trans (.block next) (.move move)
  exact .trans first (.trans second (.trans (.block start)
    (.trans (.pool (.inr (.inl site)) (zeroKeyReply_of_pc (by rw [site]; decide) back))
      (.block (tail.trans continued.1)))))

/-- Reading and publishing the original locking commitment continues
from the exact state that published the empty digest. -/
theorem ZeroKeyCommitted.trace (h : ZeroKeyCommitted flags hash xs s t out w z) :
    ZeroKeyTrace out z := by
  obtain ⟨_, read, placed⟩ := h.path
  obtain ⟨_, ⟨_, _, alloc, copy, tail⟩, last⟩ := placed.1
  refine .trans h.published.trace (.trans (.otherAlloc read.1 (by decide))
    (.trans (.otherAlloc alloc (by decide)) (.trans ?_ (.block (tail.trans last)))))
  unfold Eval.Payload.Spare.ViaCopy at copy
  split at copy
  · exact .block copy
  obtain ⟨_, move, next⟩ := copy
  exact .trans (.otherMove move) (.block next)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
