import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushReach

/-!
  # Building the signature push beside any key vector

  The builder reads only the signature vector. Its external buffer must
  avoid both operands, whichever of them own an allocation.

  Checked claims:
  * Every checked CHECKSIG call with a nonempty signature of at most 520
    bytes returns from the builder with the canonical push.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {ptr address array : Word} {hash signature key : List UInt8} {s t : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The helper returns from the inline or the external builder path with
both original vectors still in the caller's stack. -/
theorem VectorAtSigCall.push {ctx : LoopFrame}
    (h : VectorAtSigCall hash signature key ptr address array s t ctx)
    (signed : 0 < signature.length) (bound : signature.length ≤ 520)
    (space : BeforeBuffer ptr address array signature key)
    (cell : readLE t.mem 0xd04a98 8 = 0x6028) (guard : readLE t.mem 0x6028 8 = 0xc0ffee)
    (size : hash.length = 20) :
    ∃ data b out, BuiltPush hash signature key ptr address array data s t b out ctx := by
  obtain ⟨b, built⟩ := h.builderWith signed cell guard size
  obtain ⟨a, inserted⟩ := built.insertWith h cell guard size bound
  obtain ⟨p, marked⟩ := inserted.marker h built size
  obtain ⟨u, head⟩ := marked.header inserted size bound
  obtain ⟨v, branch⟩ := head.capacity built size bound
  by_cases short : signature.length ≤ 27
  · obtain ⟨last, path, pushed⟩ := branch.inlineReturn built inserted head size short
    exact ⟨pushObject, b, last, h, built, ⟨a, p, u, v, inserted, marked, head, branch,
      Or.inl ⟨short, rfl, path⟩⟩, pushed⟩
  have long := Nat.lt_of_not_ge short
  obtain ⟨g, grown⟩ := branch.grown space inserted head size long bound
  obtain ⟨back, last, path⟩ := grown.write built inserted head branch size long bound
  obtain ⟨pushed, capacity⟩ := path.returned built head branch grown long bound
  exact ⟨signatureBuffer, b, last, h, built, ⟨a, p, u, v, inserted, marked, head, branch,
    Or.inr ⟨long, rfl, capacity, g, back, grown, path⟩⟩, pushed⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
