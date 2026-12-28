import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.OrphanLibrary

/-!
  # btcd's processOrphans without orphans

  The function gets a new block and accepts the orphans that wait for it.

  Checked claims:
  * `leads_orphansNone`: if no orphan waits for the block, then the function does nothing.

  Unfinished: the proof is for the previous btcd pin, and `processOrphans` has changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {O : OrphanView} {S : Given} {r : Nat → Word} {m : Memory} {b : Word}
  {os : List (Word × Nat)} {P : Orphans} {K : Hash256}

set_option maxRecDepth 65536 in
/-- No orphan waits for the block with the hash at X11. -/
theorem leads_orphansNone (rt : Runtime G) (orphans : OrphanLibrary G O b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (maps : Linked G.p BtcdIndexRV64.image m)
    (code : Linked G.p BtcdBlockRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] os (G.deep + 224) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24)) (a₀ : r 10 = b)
    (field : Shown G.p.readable 8 (b + 224#64, 8)) (own : Within S.I (b + 224#64, 8))
    (text : Text G S (r 11) K.bytes) (pool : O.holds S m b os P)
    (none : ∀ K' x B, P K' = some (x, B) → B.header.prevBlockHash ≠ K) :
    Leads G.p G.lib ⟨btcdRV64BlockOrphansBase, r, m⟩
      (Returned G ⟨btcdRV64BlockOrphansBase, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q _ =>
        q 10 = 0#64 ∧ q 11 = 0#64) := by
  have flag := rt.flag
  subst a₀
  have shown := text.shown
  have input := text.own
  rw [K.2] at shown input
  have nothing : Covered [] ((r 2 + 18446744073709551392#64, 224) :: (r 2 + 8#64, 24) :: os) :=
    fun _ mem => nomatch mem
  have sub : ∀ s ∈ [(r 2 + 18446744073709551392#64, 224), (r 2 + 8#64, 24)],
      s ∈ (r 2 + 18446744073709551392#64, 224) :: (r 2 + 8#64, 24) :: os := fun s mem =>
    List.mem_append_left os mem
  have far : ∀ s ∈ os, Away s [(r 2 + 18446744073709551392#64, 224), (r 2 + 8#64, 24)] := by
    intro s mem
    have one := ready.frame (n := 224) (by omega) s (List.mem_append_right _ mem)
    rw [show r 2 - BitVec.ofNat 64 224 = r 2 + 18446744073709551392#64 by bv_omega] at one
    have two := ready.separate.1 s mem
    exact List.forall_mem_cons.mpr ⟨one.symm, List.forall_mem_singleton.mpr two.symm⟩
  go_start 224
  go_run
  go_meet 0x2e9e24 [5 ↦ r 2 + 18446744073709551536#64, 6 ↦ 1#64, 7, 9, 10 ↦ r 10, 13 ↦ r 11]
    with u heap
  replace pool : O.holds S heap (r 10) os P := by
    refine orphans.same pool (same_all (fun s mem => same_off ?_ (far s mem)) fun s mem x hit =>
      spares s (.tail _ (.tail _ mem)) x hit fun _ mem => nomatch mem)
    region
  replace spares := fun s mem => spares s (sub s mem)
  change Spares [(r 2 + 18446744073709551392#64, 224), (r 2 + 8#64, 24)] _ _ _ at spares
  go_run
  go_call orphans.wait _ _ _ os P K with q heap₂ slice
  · exact List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩
  · exact fun s mem => ⟨s, .tail _ (.tail _ mem), .refl⟩
  · exact ⟨fun s mem x hit other => far s mem _ (.head _) x other ((show Part
      (r 2 + 18446744073709551400#64, 24) (r 2 + 18446744073709551392#64, 224) by region) x hit),
      trivial⟩
  · refine orphans.same pool fun s mem => same_off ?_ (far s mem)
    region
  replace spares := fun s mem => spares s (sub s mem)
  change Spares [(r 2 + 18446744073709551392#64, 224), (r 2 + 8#64, 24)] _ _ _ at spares
  obtain ⟨shown₂, ⟨zero, -⟩ | ⟨_, K', x, B, -, -, -, -, -, -, -, -, some, prev⟩⟩ := slice
  swap
  · exact absurd prev (none K' x B some)
  go_run
  go_return
  exact ⟨trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.Chain
