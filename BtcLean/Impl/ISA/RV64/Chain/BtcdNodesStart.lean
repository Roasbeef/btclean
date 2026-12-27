import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNodesEnd
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.ReorgWalk

/-!
  # The start of btcd's getReorganizeNodes on RV64

  Checked claims:
  * `leads_nodesStart`: the function creates two empty lists.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {i v : Word} {e : Nat}
  {X : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The function creates two empty lists. -/
theorem leads_nodesStart (rt : Runtime G)
    (type : Constant S btcdRV64ListTypeBase btcdRV64ListType)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (i + 24#64, 24), (v, 4)] ([(i + 56#64, 8)] ++ X)
      (G.deep + 88 + 88) (e + 2 * G.fee))
    (able : ∀ s ∈ X, Able G S s) (apart : ∀ s ∈ X, Away s [(i + 56#64, 8)])
    (site : BestSite G S (r 10) i v) (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (free : LockAt m (i + 24#64) 0#64 0#64 0#64) (free' : readLE m v 4 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64BestNodesBase, r, m⟩ fun t => t.pc = 0x2dc716#64 ∧
      ∃ D L f, ReorgFrame G S r i v D L ∧
        ReorgWalk G S (nodesCall r i v X (e + 2 * G.fee) m) r i v D L f [(D, 48), (L, 48)] e X L
          [] [] t.regs t.mem ∧ ListAt t.mem D [] [] ∧ ∀ s ∈ X, Same s m t.mem := by
  have size : readLE S.start 0x50d7e0#64 8 = 48#64 := type.read 0 8 48 (by decide)
  have own : Within S.I (0x50d7e0#64, 48) := type.own
  have flag := rt.flag
  have pool := ready.pool able apart (n := 88) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  go_start 88
  replace now := now.widen (hs := X)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  have was := pool
  have able := now.able
  go_keep pool rt.newObject S _ _ 48 8 with y heap ⟨made, mine, zeros⟩
  replace pool := pool.cons_stores was able (by region) made
  have all := bytes
  clear bytes
  have made₁ := now.made
  go_run
  go_meet_keep pool 0x2dc6e0 [10] with q₁ heap
  replace all := same_all all bytes
  go_run
  have was := pool
  have able := now.able
  go_keep pool rt.newObject S _ _ 48 8 with z heap ⟨made', mine', zeros'⟩
  replace pool := pool.cons_stores was able (by region) made'
  replace all := same_all all bytes
  clear bytes
  go_run
  go_meet_keep pool 0x2dc70c [10] with q₂ heap
  replace all := same_all all bytes
  go_run 126
  obtain ⟨state, readers, wait⟩ := free
  refine leads_name (fun final => ReorgSlots r i v (z 10) (y 10)
      (readLE final (r 2 + 18446744073709551600#64) 8) final ∧
    ListAt final (z 10) [] [] ∧ ListAt final (y 10) [] [] ∧ Same (i + 56#64, 8) m final ∧
    Changes [(z 10, 48), (y 10, 48), (r 2 + 18446744073709551528#64, 88), (r 2 + 8#64, 16),
      (i + 24#64, 24), (v, 4)] heap final)
    ⟨⟨?_, ?_, ?_, rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, .new ?_ ?_ ?_, .new ?_ ?_ ?_, ?_, ?_⟩
    fun final ⟨slots, detach, attach, set, writes⟩ => ?_
  on_goal -1 =>
    have grown := pool.stores now.able writes
    have last := pool.same (by region) writes
    replace now := now.stores writes
    refine .done ⟨rfl, z 10, y 10, _, ⟨link, thread, site, frame, spill, mine', mine, by region,
      by region, by region, by region, by region, by region,
      made'.ne_zero (by decide), made.ne_zero (by decide)⟩,
      ⟨⟨now.less ?_ ?_ ?_ le_rfl (by omega), ?_, ?_, set, slots⟩, ?_, attach,
        fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩,
      detach, ?_⟩
    · region
    · region
    · region
    · go_values
    · go_values
    · rw [show X ++ elements [] = X from List.append_nil X]
      exact grown.less (by region)
    · exact same_all all last
  all_goals first | simp only [readMemory] | region

end BtcLean.Impl.ISA.RV64.Chain
