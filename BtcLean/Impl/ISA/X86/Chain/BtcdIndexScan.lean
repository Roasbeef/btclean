import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdFlushState
import BtcLean.Impl.ISA.X86.Chain.Go.IndexCall
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls

/-!
  # The loop over the new nodes of btcd's block index on x86-64

  The function flushToDB opens a transaction only if some new node has its block
  data. It looks for such a node first.

  Checked claims:
  * `leads_flushScan`: the loop finds a node with block data if the set has one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Given IndexView Now Pool)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {A : Activation} {u r : Nat → Word}
  {m start : Memory} {g : Flags} {fs : Word} {depth k cost : Nat} {hs : List (Word × Nat)}
  {todo : List Word}

/-- The processor tests the lowest bit of a byte. -/
private theorem low_bit (v : Word) :
    BitVec.setWidth 8 v &&& 1#8 = 0#8 ↔ v &&& 1#64 = 0#64 := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod, Nat.zero_mod]
  omega

set_option maxRecDepth 65536 in
/-- The loop over the new nodes looks for a node whose block is stored. It ends
at one of two addresses. -/
theorem leads_flushScan (lib : IndexLibrary G V) (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S u start [(u 4 + 8#64, 8), (u 0 + 24#64, 24), (u 0 + 56#64, 8)] []
      (G.deep + 56 + 160) cost)
    (mid : Midway G 152 u start r m)
    (now : Now G.base S A (u 4 + 18446744073709551456#64) (G.deep + 56) (flushRanges u)
      (flushHeld u) [] k m)
    (pool : Pool G.base S A (u 4 + 18446744073709551456#64) (flushHeld u) hs m)
    (visits : V.visits m (u 4 + 18446744073709551504#64) hs todo)
    (nodes : ∀ x ∈ todo, Shown (reads G.p) 1 (x + 112#64, 1) ∧ Within S.I (x + 112#64, 1)) :
    Leads G.p G.lib ⟨0x7a642b#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧
      Midway G 152 u start t.regs t.mem ∧
      Now G.base S A (u 4 + 18446744073709551456#64) (G.deep + 56) (flushRanges u) (flushHeld u)
        [] k t.mem ∧
      Spares (flushHeld u) [(u 4 + 18446744073709551456#64, 16),
        (u 4 + 18446744073709551504#64, 96)] m t.mem ∧
      Pool G.base S A (u 4 + 18446744073709551456#64) (flushHeld u) hs t.mem ∧
      (∀ s ∈ hs, Same s m t.mem) ∧
      ((t.pc = 0x7a6445#64 ∧ ∃ x ∈ todo, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64) ∨
        (t.pc = 0x7a64f9#64 ∧ ∀ x ∈ todo, readLE S.start (x + 112#64) 1 &&& 1#64 = 0#64)) := by
  induction todo generalizing r g m with
  | nil =>
    have key := lib.key visits
    simp only at key
    xgo_resume 152
    xgo_run 377
    exact .done ⟨rfl, by xgo_midway, now,
      fun _ _ _ _ _ => rfl, pool, fun _ _ _ _ => rfl,
      .inr ⟨rfl, fun _ mem => (nomatch mem)⟩⟩
  | cons x todo ih =>
    obtain ⟨some, place, value⟩ := lib.key visits
    obtain ⟨shown, own⟩ := nodes x (.head _)
    xgo_resume 152
    xgo_run
    rw [ite_eq_right some]
    xgo_run
    refine leads_branch (fun zero => ?_) (fun one => ?_)
    · xgo_run
      refine leads_next lib now pool (x := x) (todo := todo) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?onward
      case refine_1 =>
        simp only [↓readPut]
        refine lib.visits_same visits (by region) (pool.same
          (w := [(u 4 + 18446744073709551456#64, 160)]) ?_ ?_) <;> xgo_side
      case onward =>
        clear visits
        have pushed : Changes [(u 4 + 18446744073709551456#64, 16)] m
            (Btcd.RiscV.storeLE 8 m (u 4 + 18446744073709551456#64) 0x7a642b#64) := by region
        have parts : Covered [(u 4 + 18446744073709551464#64, 8),
            (u 4 + 18446744073709551504#64, 96)] [(u 4 + 18446744073709551456#64, 16),
            (u 4 + 18446744073709551504#64, 96)] := by region
        xgo_next q heap ⟨pool, bytes, visits⟩
        refine (ih code (by xgo_midway) now pool visits
          (fun x mem => nodes x (.tail _ mem))).mono ?_
        rintro t ⟨tls, mid, now, after, pool, same, ends⟩
        refine ⟨tls, mid, now, fun s mem x hit off => ?_, pool, fun s mem x hit => ?_, ?_⟩
        · refine (after s mem x hit off).trans ((spares s mem x hit ?_).trans (pushed x ?_))
          · exact outside_iff.mpr fun q one other => by
              obtain ⟨t, two, part⟩ := parts q one
              exact outside_iff.mp off t two (part x other)
          · refine outside_iff.mpr fun q one other => ?_
            obtain rfl := List.mem_singleton.mp one
            exact outside_iff.mp off _ (.head _) other
        · exact (same s mem x hit).trans (bytes s mem x hit)
        · refine ends.imp (fun ⟨at_, x, mem, one⟩ => ⟨at_, x, .tail _ mem, one⟩) fun ⟨at_, all⟩ =>
            ⟨at_, List.forall_mem_cons.mpr ⟨(low_bit _).mp zero, all⟩⟩
      all_goals xgo_side
    · exact .done ⟨rfl, by xgo_midway, now,
        fun _ _ _ _ _ => rfl, pool, fun _ _ _ _ => rfl,
        .inl ⟨rfl, x, .head _, (low_bit _).not.mp one⟩⟩

end BtcLean.Impl.ISA.X86.Chain
