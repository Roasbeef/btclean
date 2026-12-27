import BtcLean.Impl.ISA.RV64.Chain.AcceptBlockHeader

/-!
  # The verdict of `AcceptBlockHeader` of Core on RV64 for an index without failed blocks

  Checked claims:
  * `not_refused`: a header that satisfies the rules has no reason for a rejection.
  * `HeaderOutcome.decides`: the function returns true exactly if the index has the header
    already, or if the header satisfies the header rule of the specification on top of a branch
    of the index and is not too far ahead of the clock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open AcceptHeader
open Wide

variable {p : Permissions} {H : Heap (Data p)} {P : HeaderChainParams} {genesis : Hash256}
  {I : HeaderIndex} {x : BlockHeader} {c v : Word} {r : Nat → Word} {m out : Memory} {now : Nat}

/-- A header that satisfies the rules has no reason for a rejection, if no block failed and the
caller saw enough work. -/
theorem not_refused {code flag : Word} {y : Word} (index : HeaderIndexAt p H c I m)
    (clean : ∀ y ∈ I.nodes, readLE m (y + 128#64) 4 &&& 96#64 = 0#64)
    (none : I.failed.list = []) (enough : flag ≠ 0#64) (mem : y ∈ I.nodes)
    (rule : P.headerRule.Holds ((I.branch y).headers, x))
    (time : futureTimeRule.Holds (now, x)) : ¬Refusal P I x (· = now) flag m code := by
  simp only [HeaderChainParams.headerRule, Rule.all, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at rule
  obtain ⟨link, work, rules⟩ := rule
  obtain ⟨parent, rest, same, extends_⟩ := (HeaderChainParams.linkRule_holds_iff _ _).mp link
  have named : I.name y = x.prevBlockHash := by
    obtain ⟨rfl, _⟩ := List.cons.inj same
    exact extends_.symm
  have only {z : Word} (inside : z ∈ I.nodes) (eq : I.name z = x.prevBlockHash) : z = y :=
    List.inj_on_of_nodup_map index.table.distinct inside mem (eq.trans named.symm)
  rintro (⟨z, inside, _, failed⟩ | bad | ⟨z, inside, eq, bad⟩ | bad | ⟨z, inside, _, failed⟩ |
    ⟨_, _, _, n, failed, _⟩ | ⟨t, rfl, bad⟩ | bad)
  · exact failed (clean z inside)
  · exact bad ((P.pow.checkProofOfWork_iff _ _).mpr work)
  · exact bad (only inside eq ▸ rules)
  · exact bad (List.mem_map.mpr ⟨y, mem, named⟩)
  · exact failed (clean z inside)
  · rw [none] at failed
    exact absurd failed List.not_mem_nil
  · exact bad time
  · exact enough bad

/-- The function returns true exactly for a known header and for a header that satisfies the
rules on top of a branch of the index. No block of the index failed, the clock shows `now`, and
the caller saw enough work. -/
theorem HeaderOutcome.decides (h : HeaderOutcome p H P genesis I x c (· = now) r m v out)
    (index : HeaderIndexAt p H c I m)
    (clean : ∀ y ∈ I.nodes, readLE m (y + 128#64) 4 &&& 96#64 = 0#64)
    (none : I.failed.list = []) (enough : r 14 ≠ 0#64) :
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

end BtcLean.Impl.ISA.RV64.Chain
