import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Decides
import BtcLean.Impl.ISA.X86.Chain.AcceptBlockHeader

/-!
  # The verdict of `AcceptBlockHeader` of Core on x86-64 for an index without failed blocks

  Checked claims:
  * `HeaderOutcome.decides`: the function returns true exactly if the index has the header
    already, or if the header satisfies the header rule of the specification on top of a branch
    of the index and is not too far ahead of the clock.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeaderIndex HeaderIndexAt not_refused)
open BtcLean.Impl.ISA.Symbolic
open AcceptHeader
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {P : HeaderChainParams} {genesis : Hash256}
  {I : HeaderIndex} {x : BlockHeader} {c v : Word} {r : Nat → Word} {m out : Memory} {now : Nat}

/-- The function returns true exactly for a known header and for a header that satisfies the
rules on top of a branch of the index. No block of the index failed, the clock shows `now`, and
the caller saw enough work. -/
theorem HeaderOutcome.decides (h : HeaderOutcome p H P genesis I x c (· = now) r m v out)
    (index : HeaderIndexAt (user p) H c I m)
    (clean : ∀ y ∈ I.nodes, readLE m (y + 128#64) 4 &&& 96#64 = 0#64)
    (none : I.failed.list = []) (enough : enoughWork r ≠ 0#64) :
    v = 1#64 ↔ I.Has x.hash ∨ (∃ y ∈ I.nodes, P.headerRule.Holds ((I.branch y).headers, x)) ∧
      futureTimeRule.Holds (now, x) := by
  refine ⟨fun yes => or_iff_not_imp_left.mpr fun new => ?_, fun good => ?_⟩
  · obtain ⟨y, mem, _, rule, _, rfl, time⟩ := h.rule yes new
    exact ⟨⟨y, mem, rule⟩, time⟩
  rcases h with ⟨yes, _⟩ | ⟨yes, _⟩ | ⟨_, code, refused, new, _⟩
  · exact yes
  · exact yes
  rcases good with known | ⟨⟨y, mem, rule⟩, time⟩
  · rcases new with rfl | rfl | new
    · cases refused with
      | known z inside _ failed => exact absurd (clean z inside) failed
    · cases refused with
      | total bad => exact absurd bad enough
    · exact absurd known new
  · exact absurd refused (not_refused index clean none enough mem rule time)

end BtcLean.Impl.ISA.X86.Chain
