import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceLock

/-!
  # The RV64 empty key's digest trace

  The hash handler allocates the reader before initializing both
  objects. Each of the four method responses starts at the state
  reached by the preceding instructions.

  Checked claims:
  * The reader allocation and fill use the common service.
  * The checked method calls and responses form one trace from
    the empty key's HASH160 entry to the final digest.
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

/-- The original reader allocation and fill precede the checked hash
constructor and the call to the first method. -/
theorem ZeroKeyTrace.writing
    (h : KeyHash.EmptyWriting sig hash xs [] (firstPtr xs) 0 (SequencePool.headers 4) 0
      s (Eq t)) : ZeroKeyTrace t s := by
  obtain ⟨r, c, a, b, d, e, f, ctor, init, last, _⟩ := h.prior
  obtain ⟨sha, atCtor, _⟩ := ctor
  obtain ⟨buffer, tail, published, _⟩ := sha
  obtain ⟨eq, path, pc, _, _, _, link, answer, _⟩ := buffer
  change t = r at eq
  subst r
  have alloc : ZeroKeyTrace c a :=
    .pool (.inl pc) (zeroKeyReply_of_link (by rw [link]; decide) answer)
  obtain ⟨_, _, before, _, enter, site, _, _, _, _, _, _, reply, _⟩ := tail
  have filled : ZeroKeyTrace a b :=
    .trans (.block (before.trans enter))
      (.pool (.inr (.inr (.inl site))) (zeroKeyReply_of_pc (by rw [site]; decide) reply))
  exact .trans (.block path) (.trans alloc (.trans filled
    (.block (published.1.trans (atCtor.1.trans (init.1.trans last))))))

/-- Each method receives the output of the previous call. The final
service writes its digest to the original reader allocation. -/
theorem ZeroKeyReachedDigest.trace
    (h : ZeroKeyReachedDigest flags sig hash signature t out) : ZeroKeyTrace t out := by
  obtain ⟨x, one, z, two, v, w, u, three, y, four, first, second, third, fourth, rfl, _⟩ := h
  have a := ZeroKeyTrace.writing first
  have b := ZeroKeyTrace.service (.shaWrite first one)
  have c := ZeroKeyTrace.service (.shaFinish second two)
  have d := ZeroKeyTrace.service (.ripemdWrite third three)
  have e := ZeroKeyTrace.service (.ripemdFinish fourth four)
  have mid := third.1.2.1.trans (third.2.1.1.trans third.2.2.1)
  exact .trans a (.trans b (.trans (.block second.trace) (.trans c
    (.trans (.block mid) (.trans d (.trans (.block fourth.2.1) e))))))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
