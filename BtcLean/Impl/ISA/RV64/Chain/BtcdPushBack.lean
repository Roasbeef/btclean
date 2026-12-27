import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.ReorgRenew

/-!
  # Adding a block to the back of a list on RV64

  The second list of getReorganizeNodes has the blocks of the best chain that the
  reorganization detaches. Each block goes to the back of the list.

  Checked claims:
  * `leads_pushBack`: `PushBack` adds the node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {i v D L f a : Word} {e : Nat} {new X : List (Word × Nat)} {xs vs : List Word}

set_option maxRecDepth 65536 in
/-- `PushBack` adds the node at `a` to the list at `D`. -/
theorem leads_pushBack (rt : Runtime G)
    (elem : Constant S btcdRV64ElementTypeBase btcdRV64ElementType)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new (e + G.fee) X D xs vs r m)
    (now_ : readLE m (u 2 + 18446744073709551568#64) 8 = a) :
    Leads G.p G.lib ⟨0x2dc8ea#64, r, m⟩ fun t => t.pc = 0x2dc8d8#64 ∧ ∃ x,
      ReorgWalk G S A u i v D L f new e X D (xs ++ [x]) (vs ++ [a]) t.regs t.mem ∧ t.regs 5 = a ∧
        (∀ s ∈ X, Same s m t.mem) ∧ Same (L, 48) m t.mem := by
  obtain ⟨⟨now, top, thread, set, slots⟩, pool, list, far, owned, fresh⟩ := id walk
  obtain ⟨back, detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, thread', -, frame, spill, detach', attach', away, away₁, away₂, away₅, away₃,
    away₄, some₁, some₂⟩ := fr
  have still := now.world.still
  delta reorgHolds reorgWrites at now pool
  have first := list.first
  have last := list.last
  have size : readLE S.start 0x533cc0#64 8 = 40#64 := elem.read 0 8 40 (by decide)
  have own : Within S.I (0x533cc0#64, 48) := elem.own
  have some : xs.headD D ≠ 0#64 := by
    cases xs with
    | nil => exact some₁
    | cons x _ => exact list.some x (.head _)
  have flag := rt.flag
  have head : Owned G.p.readable G.p.writable 8 (xs.getLastD D, 40) := by
    obtain rfl | ⟨ys, y, rfl⟩ := xs.eq_nil_or_concat'
    · exact (by region : Owned G.p.readable G.p.writable 8 (D, 40))
    · rw [List.getLastD_concat]
      exact owned _ (mem_elements (by simp))
  have living := now.live
  go_run
  rw [ite_eq_right some]
  go_run
  have was := pool
  have able := now.able
  go_keep pool rt.newObject S _ _ 40 8 with y heap ⟨made, mine, zeros⟩
  replace pool := pool.cons_stores was able (by region) made
  have near : ∀ s ∈ X ++ elements xs, Apart (y 10, 40) s := fun s mem =>
    (pool.away s mem _ (.head _)).symm
  have all := bytes
  clear bytes
  have top' : Same (D, 48) m heap := by region
  go_run
  go_meet_keep pool 0x2dc962 [5 ↦ a, 10] with q₁ heap
  replace all := same_all all bytes
  go_run
  go_meet_keep pool 0x2dc982 [5 ↦ a, 6 ↦ xs.getLastD D, 10] with q₂ heap
  replace all := same_all all bytes
  obtain ⟨end_, rest, slot, parts, off, apart, grown⟩ := list.back (x := y 10)
    (away_cons (by region) fun s mem => near s (List.mem_append_right _ mem))
    (made.ne_zero (by decide))
  have off₁ : Away (xs.getLastD D, 8) [(D + 8#64, 40), (y 10, 40), (L, 48), (v, 4),
      (i + 24#64, 24), (i + 56#64, 8), (u 2 + 8#64, 16), (u 2 + 18446744073709551528#64, 88)] := by
    refine away_cons (off _ (by simp)) ?_
    repeat' first | exact away_nil | refine away_cons ?_ ?_
    all_goals exact link_apart slot (by region) fun s mem =>
      pool.away s (List.mem_append_right _ mem) _ (by simp)
  have still := now.world.still
  have beyond : readLE heap (xs.getLastD D) 8 = D :=
    ((link_same slot (by region) fun s mem => all s (List.mem_append_right _ mem)).read .refl).trans
      end_
  go_run
  go_meet_keep pool 0x2dc9aa [5 ↦ a, 6 ↦ xs.getLastD D, 8 ↦ D, 10] with q₃ heap
  replace all := same_all all bytes
  go_run
  refine leads_name (fun mid => (Linked G.p BtcdBestRV64.image mid ∧
    Linked G.p BtcdJumpsRV64.image mid) ∧ (readLE mid (xs.getLastD D) 8 = y 10 ∧
    readLE mid (D + 8#64) 8 = xs.getLastD D ∧
    readLE mid (D + 40#64) 8 = readLE m (D + 40#64) 8 ∧
    readLE mid (y 10) 8 = D ∧ readLE mid (y 10 + 8#64) 8 = xs.getLastD D ∧
    readLE mid (y 10 + 24#64) 8 = btcdRV64NodePointerTypeBase ∧
    readLE mid (y 10 + 32#64) 8 = a ∧ (xs ≠ [] → readLE mid D 8 = readLE m D 8)) ∧
    ReorgSlots u i v D L f mid ∧ Same (L, 48) m mid ∧ Same (i + 56#64, 8) m mid ∧
    Changes [(xs.getLastD D, 8), (y 10, 40)] heap mid) ⟨⟨code, jumps⟩, ?_, ?_, ?_, ?_, ?_⟩
    fun mid ⟨⟨code, jumps⟩, ⟨two, last', count, next, prev, type, value, front⟩, slots, other,
      index, writes⟩ => ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun some => ?_⟩
    on_goal 8 => have := apart some
    all_goals simp only [readMemory]
    rfl
  · exact slots.same (by region) (by region) (by region) (slots.free.same (by region))
      (by simp only [readMemory])
  · region
  · region
  · region
  have cover : Covered [(xs.getLastD D, 8), (y 10, 40)] (((y 10, 40) :: reorgWrites u i v D L) ++
      (X ++ elements xs)) := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩
    obtain ⟨q, mem, part⟩ := slot _ (.head _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp, part⟩
    · exact ⟨q, List.mem_append_right _ (List.mem_append_right _ mem), part⟩
  obtain ⟨now, pool⟩ := now.commit pool (writes.parts cover)
  have still := now.world.still
  go_meet_keep pool 0x2dc8c6 [5 ↦ a, 6 ↦ D, 7 ↦ D, 10] with q₄ heap
  go_run 576
  have beyond : readLE heap (xs.getLastD D) 8 = y 10 :=
    ((link_same slot (by region) fun s mem =>
      bytes s (List.mem_append_right _ mem)).read .refl).trans two
  have front' : xs ≠ [] → readLE heap D 8 = readLE m D 8 := fun some =>
    ((by region : Same (D, 48) mid heap).read (by region)).trans (front some)
  refine leads_name (fun final => (readLE final (xs.getLastD D) 8 = y 10 ∧
    readLE final (D + 8#64) 8 = y 10 ∧
    readLE final (D + 40#64) 8 = readLE m (D + 40#64) 8 + 1#64 ∧
    readLE final (y 10) 8 = D ∧ readLE final (y 10 + 8#64) 8 = xs.getLastD D ∧
    ElementAt final D (y 10) a ∧ (xs ≠ [] → readLE final D 8 = readLE m D 8)) ∧
    ReorgSlots u i v D L f final ∧ Same (L, 48) mid final ∧ Same (i + 56#64, 8) mid final ∧
    Changes [(D + 8#64, 40), (y 10, 40)] heap final) ⟨?_, ?_, ?_, ?_, ?_⟩
    fun final ⟨⟨two, last, count, next, prev, value, front⟩, slots, other', index', writes'⟩ => ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun some => ?_⟩
    on_goal 9 => refine Eq.trans ?_ (front' some)
    all_goals simp only [readMemory]
  · exact slots.same (by region) (by region) (by region) (slots.free.same (by region))
      (by have := slots.free'; simp only [readMemory])
  · region
  · region
  · region
  have fresh' : Fresh G A.mem heap [] (y 10, 40) :=
    (made.chain (old' := []) (fun _ mem => (nomatch mem)) fun x use => by
      rw [live_same (m := m) able (by region)]
      exact living x use).last (now.held _ (.head _))
  have near' (s : Word × Nat) (mem : s ∈ X ++ elements xs) : Apart s (D + 8#64, 40) :=
    (pool.away s mem (D, 48) (by simp)).mono_right (by region)
  have old (s : Word × Nat) (mem : s ∈ X ++ elements xs) (off : Apart s (xs.getLastD D, 8)) :
      Same s m final :=
    same_trans (all s mem) <| same_trans
      (same_off writes (away_cons off (away_cons (near s mem).symm away_nil))) <| same_trans
        (bytes s mem) (same_off writes' (away_cons (near' s mem)
          (away_cons (near s mem).symm away_nil)))
  have clear (s : Word × Nat) (mem : s ∈ X) : Apart s (xs.getLastD D, 8) :=
    (link_apart slot (pool.away s (List.mem_append_left _ mem) (D, 48) (by simp)).symm
      fun q one => far q one s mem).symm
  replace now := now.less (fun t mem => ⟨t, mem, .refl⟩) (fun t mem => ⟨t, mem, .refl⟩)
    (fun t mem => ⟨t, mem, .refl⟩) le_rfl (Nat.add_sub_cancel e G.fee).ge
  refine .done ⟨rfl, y 10, ReorgWalk.renew (more := [(y 10, 40)]) now pool writes' ?_ ?_ slots
    ?_ ?_ (grown final a ?_ two last count next prev value front) ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨⟨(D, 48), by simp, by region⟩,
      List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩
  · exact same_trans set (same_trans index (same_trans (by region) index'))
  · simp only [↓readPut]
  · simp only [↓readPut]
  · intro t mem
    obtain ⟨q, one, part⟩ := parts t mem
    have whole := List.mem_append_right X one
    refine same_trans (fun x hit => all q whole x (part x hit)) <| same_trans
      (same_off writes (away_cons (off t (.tail _ mem)).symm
        (away_cons ((near q whole).symm.mono part) away_nil))) <| same_trans
          (fun x hit => bytes q whole x (part x hit)) (same_off writes'
            (away_cons ((near' q whole).mono part) (away_cons ((near q whole).symm.mono part)
              away_nil)))
  · intro s mem
    rw [elements, List.map_append] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_right _ mem
    · exact List.mem_append_left _ mem
  · exact List.forall_mem_cons.mpr ⟨fun s mem => near s (List.mem_append_left _ mem), far⟩
  · exact List.forall_mem_cons.mpr ⟨mine, owned⟩
  · exact List.forall_mem_cons.mpr ⟨fresh', fun s mem => (fresh s mem).last
      (pool.held s (List.mem_append_right _ mem))⟩
  · exact List.forall_mem_singleton.mpr (by region)
  · simp only [↓readPut]
  · exact fun s mem => old s (List.mem_append_left _ mem) (clear s mem)
  · exact same_trans other (same_trans (by region) other')

end BtcLean.Impl.ISA.RV64.Chain
