import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.X86.Chain.BtcdNodesEnd
import BtcLean.Impl.ISA.X86.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.ReorgWalk

/-!
  # The start of btcd's getReorganizeNodes on x86-64

  Checked claims:
  * `leads_nodesStart`: the function creates two empty lists.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BestSite Constant Given elements same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {i v : Word} {e : Nat}
  {g : Flags} {fs : Word}
  {X : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The function creates two empty lists. -/
theorem leads_nodesStart (rt : Runtime G)
    (type : Constant S btcdAMD64ListTypeBase btcdAMD64ListType)
    (code : Linked G.p BtcdBestAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (i + 24#64, 24), (v, 4)] ([(i + 56#64, 8)] ++ X)
      (G.deep + 104 + 96) (e + 2 * G.fee))
    (able : ∀ s ∈ X, Able G.base S s) (apart : ∀ s ∈ X, Away s [(r 4, 8), (i + 56#64, 8)])
    (home : Away (r 4, 8) [(i + 56#64, 8)]) (site : BestSite G.base S (r 0) i v)
      (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (free : LockAt m (i + 24#64) 0#64 0#64 0#64) (free' : readLE m v 4 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64BestNodesBase, r, g, m, fs⟩ fun t => t.fsBase = fs ∧
      t.pc = 0x7a76e0#64 ∧
      ∃ D L f, ReorgFrame G S (nodesCall r i v X (e + 2 * G.fee) m) r i v D L ∧
        ReorgWalk G S (nodesCall r i v X (e + 2 * G.fee) m) r i v D L f [(D, 48), (L, 48)] e X L
          [] [] t.regs t.mem ∧ ListAt t.mem D [] [] ∧ ∀ s ∈ X, Same s m t.mem := by
  have size : readLE S.start 0xa41f80#64 8 = 48#64 := type.read 0 8 48 (by decide)
  have own : Within S.I (0xa41f80#64, 48) := type.own
  have flag := rt.flag
  have pool := ready.pool able apart (n := 96) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  xgo_start 88
  replace now := now.widen (hs := X)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  have was := pool
  have able := now.able
  xgo_keep pool rt.newObject S _ _ _ _ 48 8 with y heap ⟨made, mine, zeros⟩
  replace pool := pool.cons_stores was able (by region) made
  have all := bytes
  clear bytes
  have made₁ := now.made
  xgo_run
  xgo_meet_keep pool 0x7a769a [0] with q₁ heap
  replace all := same_all all bytes
  xgo_run
  have was := pool
  have able := now.able
  xgo_keep pool rt.newObject S _ _ _ _ 48 8 with z heap ⟨made', mine', zeros'⟩
  replace pool := pool.cons_stores was able (by region) made'
  replace all := same_all all bytes
  clear bytes
  xgo_run
  xgo_meet_keep pool 0x7a76cc [0] with q₂ heap
  replace all := same_all all bytes
  xgo_run 128
  obtain ⟨state, readers, wait⟩ := free
  refine leads_name (fun final => ReorgSlots r i v (z 0) (y 0)
      (readLE final (r 4 + 18446744073709551592#64) 8) final ∧
    ListAt final (z 0) [] [] ∧ ListAt final (y 0) [] [] ∧ Same (i + 56#64, 8) m final ∧
    readLE final (r 4 + 18446744073709551608#64) 8 = r 5 ∧ Changes
      [(z 0, 48), (y 0, 48), (r 4 + 18446744073709551520#64, 96), (r 4 + 8#64, 16),
      (i + 24#64, 24), (v, 4)] heap final)
    ⟨⟨?_, ?_, rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, .new ?_ ?_ ?_, .new ?_ ?_ ?_, ?_, ?_, ?_⟩
    fun final ⟨slots, detach, attach, set, saved, wrote⟩ => ?_
  on_goal -1 =>
    have grown := pool.stores now.able wrote
    have last := pool.same (by region) wrote
    replace now := now.stores wrote
    refine .done ⟨rfl, rfl, z 0, y 0, _, ⟨ready'.link, ready'.high, top, thread, low_zero,
        high_zero, below, site, frame, spill, mine', mine, by region,
      by region, by region, by region, by region, by region, by region,
      made'.ne_zero (by decide), made.ne_zero (by decide)⟩,
      ⟨⟨now.less ?_ ?_ ?_ le_rfl (by omega), ?_, set, slots⟩, ?_, attach,
        fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩,
      detach, ?_⟩
    · region
    · region
    · region
    · xgo_midway
    · rw [show X ++ elements [] = X from List.append_nil X]
      exact grown.less (by region)
    · exact same_all all last
  all_goals first | simp only [readMemory] | region

end BtcLean.Impl.ISA.X86.Chain
