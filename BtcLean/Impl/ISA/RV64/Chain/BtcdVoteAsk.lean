import BtcLean.Impl.ISA.RV64.Chain.BtcdBarrierMove
import BtcLean.Impl.ISA.RV64.Chain.BtcdChecker
import BtcLean.Impl.ISA.RV64.Chain.BtcdNodeHeader
import BtcLean.Impl.ISA.RV64.Chain.BtcdVoteTime
import BtcLean.Impl.ISA.RV64.Chain.HeaderTree

/-!
  # The questions about the time of a vote in btcd on RV64

  The methods `HasStarted` and `HasEnded` of the deploymentChecker get a block. They make
  the header of the block in a new object and ask the start or the end of the vote.

  Checked claims:
  * `leads_checkerStarted`: the vote has started if the median time of the block is not below
    the start.
  * `leads_checkerEnded`: the vote is over if the median time is not below the end.
  * `leads_voteStarted`, `leads_voteEnded`: the same for the pointer to the question.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader} {d b i : Word}
  {f : List (BitVec 8) → Word} {n : Nat} {F : SoftFork}

/-- The median time does not depend on the hash of the previous block. -/
theorem medianTimePast_parent (H : Hash256) :
    medianTimePast ({ h with prevBlockHash := H } :: l) = medianTimePast (h :: l) := rfl

set_option maxRecDepth 65536 in
/-- `HasStarted` compares the median time of the node at X12 with the start. -/
theorem leads_checkerStarted (bulk : BulkBarrier G) (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G S V T b i f n) (fork : ForkAt G S (r 10) b F)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (i + 40#64, 4)] []
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136) (15 * G.fee + 176))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (free : readLE m (i + 40#64) 4 = 0#64) (chain : ChainAt G S (r 12) (h :: y :: l))
    (known : T y.hash = y :: l) (low : l.length + 2 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64CheckerStartedBase, r, m⟩
      (Returned G ⟨btcdRV64CheckerStartedBase, r, m⟩ [(r 2 + 8#64, 24), (i + 40#64, 4)]
        (15 * G.fee + 176) fun q heap =>
          q 10 = (if ∀ s ∈ F.start, s ≤ medianTimePast (h :: y :: l) then 1#64 else 0#64) ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  have code' := code
  obtain ⟨jumps, votes, header, index, work, time⟩ := code'
  have lock := site.lock
  have flag := libs.rt.flag
  have shown := fork.shown
  have own := fork.own
  have table : readLE S.start (r 10 + 16#64) 8 = 0x5d5148#64 := fork.starter
  have shown₁ : Shown G.p.readable 8 (0x5d5148#64, 32) := libs.votes.starter.shown
  have own₁ : Within S.I (0x5d5148#64, 32) := libs.votes.starter.constant.own
  have method : readLE S.start 0x5d5160#64 8 = 0x2b2d40#64 :=
    libs.votes.starter.constant.read 24 8 0x2b2d40 (by decide)
  have type : Within S.I (0x547020#64, 48) := libs.votes.header.constant.own
  have size : readLE S.start 0x547020#64 8 = 104#64 :=
    libs.votes.header.constant.read 0 8 104 (by decide)
  have some : readLE S.start 0x547028#64 8 = 96#64 :=
    libs.votes.header.constant.read 8 8 96 (by decide)
  have shown₂ : Shown G.p.readable 8 (0x547020#64, 48) := libs.votes.header.shown
  go_start 136
  go_run
  go_call libs.rt.newObject _ _ _ 104 8 with q₁ heap ⟨fresh, obj, zeros⟩
  clear zeros
  replace free := free_same (m' := heap) free (by region)
  go_run
  go_call leads_nodeHeader votes libs.globals with q₂ heap made
  replace free := free_same (m' := heap) free (by region)
  go_run
  refine leads_meet now (at_ := 0x2f71c2#64)
    (rest := fun q => q 2 = r 2 + 18446744073709551480#64 ∧ q 27 = G.thread) ?_ ?_
  · refine leads_branch (fun off => ?_) fun on => ?_
    · exact .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut]⟩,
        now, fun _ _ _ _ _ => rfl⟩
    · go_run
      go_call leads_barrierMove (n := 104) (k := 96) bulk votes with q heap ⟨⟩
      exact .done ⟨rfl, ⟨by assumption, by assumption⟩, now, by assumption⟩
  · intro q heap keep now still spares frozen
    obtain ⟨top, thread'⟩ := keep
    rv_transport frozen
    replace made := made.same (heap := heap) (by region)
    replace free := free_same (m' := heap) free (by region)
    go_run 208
    refine leads_have (fun heap => HeaderWords heap (q₁ 10) { h with prevBlockHash := y.hash })
      (made.copy (copy_words (n := 13) fun k lt => ?_)) fun done => ?_
    · interval_cases k
      all_goals simp only [readMemory, Nat.reduceMul, BitVec.add_assoc, addLiterals,
        BitVec.add_zero]
    go_run
    go_settle heap [(q₁ 10, 104)] with jumps, votes, header, index, work, time, done
    replace free := free_same (m' := heap) free (by region)
    refine leads_frozen [(q₁ 10, 104)]
      [(r 2 + 18446744073709551480#64, 136), (r 2 + 8#64, 24), (i + 40#64, 4)]
      (14 * G.fee + 176) now ?_ ?_ ?_ ?_ ?_ fun more now => ?_
    · exact List.forall_mem_singleton.mpr ((now.made (q₁ 10, 104) (by simp)).lasting now.first
        (List.forall_mem_nil _))
    · region
    · region
    · simp only [List.forall_mem_cons]
      exact ⟨by region, by region, by region, List.forall_mem_nil _⟩
    · omega
    have head := done.header (S := S) obj.toShown
    generalize S.keep heap [(q₁ 10, 104)] = S' at more now head
    replace guard_in := more.within guard_in
    replace skirts := now.skirts
    replace still := now.world.still
    replace libs := libs.more more
    go_call leads_starterStarted libs (code := ⟨jumps, votes, header, index, work, time⟩)
      (site.more libs.lib more) (more.timer fork.start) with q₂ heap ⟨answer, unlocked⟩
    · rw [known]
      exact List.cons_ne_nil _ _
    · rw [known]
      exact low
    rw [known, medianTimePast_parent] at answer
    go_run
    go_return
    exact ⟨trivial, unlocked⟩

set_option maxRecDepth 65536 in
/-- `HasEnded` compares the median time of the node at X12 with the end. -/
theorem leads_checkerEnded (bulk : BulkBarrier G) (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G S V T b i f n) (fork : ForkAt G S (r 10) b F)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (i + 40#64, 4)] []
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136) (15 * G.fee + 176))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (free : readLE m (i + 40#64) 4 = 0#64) (chain : ChainAt G S (r 12) (h :: y :: l))
    (known : T y.hash = y :: l) (low : l.length + 2 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64CheckerEndedBase, r, m⟩
      (Returned G ⟨btcdRV64CheckerEndedBase, r, m⟩ [(r 2 + 8#64, 24), (i + 40#64, 4)]
        (15 * G.fee + 176) fun q heap =>
          q 10 = (if ∃ s ∈ F.stop, s ≤ medianTimePast (h :: y :: l) then 1#64 else 0#64) ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  have code' := code
  obtain ⟨jumps, votes, header, index, work, time⟩ := code'
  have lock := site.lock
  have flag := libs.rt.flag
  have shown := fork.shown
  have own := fork.own
  have table : readLE S.start (r 10 + 32#64) 8 = 0x5d5168#64 := fork.ender
  have shown₁ : Shown G.p.readable 8 (0x5d5168#64, 32) := libs.votes.ender.shown
  have own₁ : Within S.I (0x5d5168#64, 32) := libs.votes.ender.constant.own
  have method : readLE S.start 0x5d5180#64 8 = 0x2b2e18#64 :=
    libs.votes.ender.constant.read 24 8 0x2b2e18 (by decide)
  have type : Within S.I (0x547020#64, 48) := libs.votes.header.constant.own
  have size : readLE S.start 0x547020#64 8 = 104#64 :=
    libs.votes.header.constant.read 0 8 104 (by decide)
  have some : readLE S.start 0x547028#64 8 = 96#64 :=
    libs.votes.header.constant.read 8 8 96 (by decide)
  have shown₂ : Shown G.p.readable 8 (0x547020#64, 48) := libs.votes.header.shown
  go_start 136
  go_run
  go_call libs.rt.newObject _ _ _ 104 8 with q₁ heap ⟨fresh, obj, zeros⟩
  clear zeros
  replace free := free_same (m' := heap) free (by region)
  go_run
  go_call leads_nodeHeader votes libs.globals with q₂ heap made
  replace free := free_same (m' := heap) free (by region)
  go_run
  refine leads_meet now (at_ := 0x2f72b2#64)
    (rest := fun q => q 2 = r 2 + 18446744073709551480#64 ∧ q 27 = G.thread) ?_ ?_
  · refine leads_branch (fun off => ?_) fun on => ?_
    · exact .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut]⟩,
        now, fun _ _ _ _ _ => rfl⟩
    · go_run
      go_call leads_barrierMove (n := 104) (k := 96) bulk votes with q heap ⟨⟩
      exact .done ⟨rfl, ⟨by assumption, by assumption⟩, now, by assumption⟩
  · intro q heap keep now still spares frozen
    obtain ⟨top, thread'⟩ := keep
    rv_transport frozen
    replace made := made.same (heap := heap) (by region)
    replace free := free_same (m' := heap) free (by region)
    go_run 208
    refine leads_have (fun heap => HeaderWords heap (q₁ 10) { h with prevBlockHash := y.hash })
      (made.copy (copy_words (n := 13) fun k lt => ?_)) fun done => ?_
    · interval_cases k
      all_goals simp only [readMemory, Nat.reduceMul, BitVec.add_assoc, addLiterals,
        BitVec.add_zero]
    go_run
    go_settle heap [(q₁ 10, 104)] with jumps, votes, header, index, work, time, done
    replace free := free_same (m' := heap) free (by region)
    refine leads_frozen [(q₁ 10, 104)]
      [(r 2 + 18446744073709551480#64, 136), (r 2 + 8#64, 24), (i + 40#64, 4)]
      (14 * G.fee + 176) now ?_ ?_ ?_ ?_ ?_ fun more now => ?_
    · exact List.forall_mem_singleton.mpr ((now.made (q₁ 10, 104) (by simp)).lasting now.first
        (List.forall_mem_nil _))
    · region
    · region
    · simp only [List.forall_mem_cons]
      exact ⟨by region, by region, by region, List.forall_mem_nil _⟩
    · omega
    have head := done.header (S := S) obj.toShown
    generalize S.keep heap [(q₁ 10, 104)] = S' at more now head
    replace guard_in := more.within guard_in
    replace skirts := now.skirts
    replace still := now.world.still
    replace libs := libs.more more
    go_call leads_enderEnded libs (code := ⟨jumps, votes, header, index, work, time⟩)
      (site.more libs.lib more) (more.timer fork.stop) with q₂ heap ⟨answer, unlocked⟩
    · rw [known]
      exact List.cons_ne_nil _ _
    · rw [known]
      exact low
    rw [known, medianTimePast_parent] at answer
    go_run
    go_return
    exact ⟨trivial, unlocked⟩

set_option maxRecDepth 65536 in
/-- `HasStarted` compares the median time of the node at X11 with the start of the vote. -/
theorem leads_voteStarted (bulk : BulkBarrier G) (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G S V T b i f n) (fork : ForkAt G S d b F) (ask : CheckerAt G m (r 10) d b)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (i + 40#64, 4)] [(r 10, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32) (15 * G.fee + 176))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (free : readLE m (i + 40#64) 4 = 0#64) (chain : ChainAt G S (r 11) (h :: y :: l))
    (known : T y.hash = y :: l) (low : l.length + 2 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64PointerStartedBase, r, m⟩
      (Returned G ⟨btcdRV64PointerStartedBase, r, m⟩ [(r 2 + 8#64, 16), (i + 40#64, 4)]
        (15 * G.fee + 176) fun q heap =>
          q 10 = (if ∀ s ∈ F.start, s ≤ medianTimePast (h :: y :: l) then 1#64 else 0#64) ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  obtain ⟨some, shown, parameters, chained⟩ := ask
  have lock := site.lock
  go_start 32
  go_run
  rw [ite_eq_right some]
  go_run
  go_call leads_checkerStarted bulk libs (code := ⟨jumps, votes, header, index, work, time⟩) site
    fork with q heap ⟨answer, unlocked⟩
  · exact free_same free (by region)
  go_run
  go_return
  exact ⟨trivial, unlocked⟩

set_option maxRecDepth 65536 in
/-- `HasEnded` compares the median time of the node at X11 with the end of the vote. -/
theorem leads_voteEnded (bulk : BulkBarrier G) (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G S V T b i f n) (fork : ForkAt G S d b F) (ask : CheckerAt G m (r 10) d b)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (i + 40#64, 4)] [(r 10, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32) (15 * G.fee + 176))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (free : readLE m (i + 40#64) 4 = 0#64) (chain : ChainAt G S (r 11) (h :: y :: l))
    (known : T y.hash = y :: l) (low : l.length + 2 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64PointerEndedBase, r, m⟩
      (Returned G ⟨btcdRV64PointerEndedBase, r, m⟩ [(r 2 + 8#64, 16), (i + 40#64, 4)]
        (15 * G.fee + 176) fun q heap =>
          q 10 = (if ∃ s ∈ F.stop, s ≤ medianTimePast (h :: y :: l) then 1#64 else 0#64) ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  obtain ⟨some, shown, parameters, chained⟩ := ask
  have lock := site.lock
  go_start 32
  go_run
  rw [ite_eq_right some]
  go_run
  go_call leads_checkerEnded bulk libs (code := ⟨jumps, votes, header, index, work, time⟩) site
    fork with q heap ⟨answer, unlocked⟩
  · exact free_same free (by region)
  go_run
  go_return
  exact ⟨trivial, unlocked⟩

end BtcLean.Impl.ISA.RV64.Chain
