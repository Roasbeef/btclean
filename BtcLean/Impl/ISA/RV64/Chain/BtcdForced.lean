import BtcLean.Impl.ISA.RV64.Chain.BtcdChecker
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.LogTypes

/-!
  # The soft forks that btcd forces on RV64

  On test networks a soft fork can hold from a height on that the parameters give. The
  function `ForceActive` compares this height with the one of the next block. It writes
  a line to the log if the fork is on.

  Checked claims:
  * `leads_forced`: `ForceActive` says if the fork is on without a vote.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {d b t o f : Word}
  {F : SoftFork} {l : List BlockHeader}

set_option maxRecDepth 65536 in
/-- The method of the structure compares the heights. -/
theorem leads_checkerForced (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdDeploymentRV64.image m) (logs : LogTypes S)
    (logger : Logger G S 0xa77560#64 t o f)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [] (G.deep + 72) (4 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24)) (fork : ForkAt G S (r 10) b F)
    (chain : ChainAt G S (r 12) l) :
    Leads G.p G.lib ⟨btcdRV64CheckerForcedBase, r, m⟩
      (Returned G ⟨btcdRV64CheckerForcedBase, r, m⟩ [(r 2 + 8#64, 24)] (4 * G.fee) fun q _ =>
        q 10 = if F.Forced l then 1#64 else 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x4aac20#64, 48) := logs.two.own
  have size : readLE S.start 0x4aac20#64 8 = 32#64 := logs.two.read 0 8 32 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa77560#64 8 = t := logger.table
  have object : readLE S.start 0xa77568#64 8 = o := logger.object
  have method := logger.method
  have shown₁ := fork.shown
  have own₁ := fork.own
  have always := fork.always
  have small := fork.small
  go_start 72
  go_run
  cases l with
  | nil =>
    have nil : r 12 = 0#64 := chain
    rw [nil, ite_eq_left rfl]
    go_run
    go_return
    exact (ite_eq_right fun forced => forced.1 rfl).symm
  | cons h l =>
  have shown₂ := chain.1.shown
  have own₂ := chain.1.own
  have height := chain.1.height
  have low := chain.1.low
  rw [ite_eq_right chain.1.some]
  go_run
  refine leads_branch (fun none => ?_) fun some => ?_
  · have off : F.always = 0 := (word_zero (by omega)).mp none
    go_run
    rw [next_word low, ite_eq_left (show _ < _ from ?_)]
    · go_run
      go_return
      exact (ite_eq_right fun forced => forced.2.1 off).symm
    · change l.length + 1 < 4294967295
      omega
  have on : F.always ≠ 0 := (word_zero (by omega)).not.mp some
  go_run
  rw [next_word low, half_value small.2.2]
  refine leads_branch (fun early => ?_) fun late => ?_
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at early
    go_run
    go_return
    exact (ite_eq_right fun forced => by
      have := forced.2.2
      rw [List.length_cons] at this
      omega).symm
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at late
  go_run
  go_call rt.newObject _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  go_run
  go_call rt.convT32 _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_meet 0x2f74ac [6, 10] with q₃ heap
  go_run
  go_call rt.convT32 _ _ _ with q₄ heap ⟨some₄, held₄, unseen₄, box₄, value₄⟩
  go_run
  go_meet 0x2f74e2 [13, 10] with q₅ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 4), (q₄ 10, 4)] 2 with q₆ heap ⟨⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.number _ 4 (by decide) box₂ (by region))
    · exact .inl (.number _ 4 (by decide) box₄ (by region))
  go_run
  go_return
  exact (ite_eq_left ⟨List.cons_ne_nil _ _, on, by rw [List.length_cons]; omega⟩).symm

set_option maxRecDepth 65536 in
/-- `ForceActive` says if the fork is on for the block behind the node at X11. -/
theorem leads_forced (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdDeploymentRV64.image m) (logs : LogTypes S)
    (logger : Logger G S 0xa77560#64 t o f)
    (ready : Ready G S r m [(r 2 + 8#64, 16)] [(r 10, 16)] (G.deep + 72 + 32) (4 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (ask : CheckerAt G m (r 10) d b)
    (fork : ForkAt G S d b F) (chain : ChainAt G S (r 11) l) :
    Leads G.p G.lib ⟨btcdRV64PointerForcedBase, r, m⟩
      (Returned G ⟨btcdRV64PointerForcedBase, r, m⟩ [(r 2 + 8#64, 16)] (4 * G.fee) fun q _ =>
        q 10 = if F.Forced l then 1#64 else 0#64) := by
  obtain ⟨some, shown, parameters, chained⟩ := ask
  go_start 32
  go_run
  rw [ite_eq_right some]
  go_run
  go_call leads_checkerForced rt with q heap answer
  go_run
  go_return

end BtcLean.Impl.ISA.RV64.Chain
