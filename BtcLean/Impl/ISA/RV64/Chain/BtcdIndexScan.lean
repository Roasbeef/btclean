import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet

/-!
  # The loop over the new nodes of btcd's block index

  The function flushToDB opens a transaction only if some new node has its block
  data. It looks for such a node first.

  Checked claims:
  * `leads_flushScan`: the loop finds a node with block data if the set has one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {A : Activation} {r : Nat → Word} {m : Memory}
  {sp a b c : Word} {depth k : Nat} {new hs : List (Word × Nat)} {todo : List Word}

set_option maxRecDepth 65536 in
/-- The loop over the new nodes looks for a node whose block is stored. It ends
at one of two addresses. -/
theorem leads_flushScan (lib : IndexLibrary G V) (code : Linked G.p BtcdIndexRV64.image m)
    (now : Now G S A sp depth [(sp, 152), (a, 8), (b, 24), (c, 8)]
      [(sp, 152), (a, 8), (b, 24), (c, 8)] new k m)
    (pool : Pool G S A sp [(sp, 152), (a, 8), (b, 24), (c, 8)] hs m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 152)) (deep : G.deep ≤ depth)
    (visits : V.visits m (sp + 48#64) hs todo)
    (nodes : ∀ x ∈ todo, Shown G.p.readable 1 (x + 112#64, 1) ∧ Within S.I (x + 112#64, 1))
    (top : r 2 = sp) (thread : r 27 = G.thread) :
    Leads G.p G.lib ⟨0x2ddd34#64, r, m⟩ fun t => t.regs 2 = sp ∧ t.regs 27 = G.thread ∧
      Now G S A sp depth [(sp, 152), (a, 8), (b, 24), (c, 8)]
        [(sp, 152), (a, 8), (b, 24), (c, 8)] new k t.mem ∧
      Spares [(sp, 152), (a, 8), (b, 24), (c, 8)] [(sp + 8#64, 8), (sp + 48#64, 96)] m t.mem ∧
      Pool G S A sp [(sp, 152), (a, 8), (b, 24), (c, 8)] hs t.mem ∧ (∀ s ∈ hs, Same s m t.mem) ∧
      ((t.pc = 0x2ddd4a#64 ∧ ∃ x ∈ todo, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64) ∨
        (t.pc = 0x2dddde#64 ∧ ∀ x ∈ todo, readLE S.start (x + 112#64) 1 &&& 1#64 = 0#64)) := by
  induction todo generalizing r m with
  | nil =>
    have key := lib.key visits
    simp only at key
    go_run 334
    exact .done ⟨top, thread, now,
      fun _ _ _ _ _ => rfl, pool, fun _ _ _ _ => rfl,
      .inr ⟨rfl, fun _ mem => (nomatch mem)⟩⟩
  | cons x todo ih =>
    obtain ⟨some, place, value⟩ := lib.key visits
    obtain ⟨shown, own⟩ := nodes x (.head _)
    have still := now.world.still
    go_run
    rw [ite_eq_right some]
    go_run
    refine leads_branch (fun zero => ?_) (fun one => ?_)
    · go_run
      refine leads_next lib now pool (x := x) (todo := todo) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_12 =>
        clear visits
        go_next q heap ⟨pool, bytes, visits⟩
        refine (ih code now pool visits (fun x mem => nodes x (.tail _ mem)) ‹_› ‹_›).mono ?_
        rintro t ⟨top, thread, now, after, pool, same, ends⟩
        refine ⟨top, thread, now, fun s mem x hit off => ?_, pool, fun s mem x hit => ?_, ?_⟩
        · exact (after s mem x hit off).trans (spares s mem x hit off)
        · exact (same s mem x hit).trans (bytes s mem x hit)
        · refine ends.imp (fun ⟨at_, x, mem, one⟩ => ⟨at_, x, .tail _ mem, one⟩) fun ⟨at_, all⟩ =>
            ⟨at_, List.forall_mem_cons.mpr ⟨zero, all⟩⟩
      all_goals go_side
    · exact .done ⟨top, thread, now,
        fun _ _ _ _ _ => rfl, pool, fun _ _ _ _ => rfl,
        .inl ⟨rfl, x, .head _, one⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
