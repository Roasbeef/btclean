import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.X86.Chain.Go.OwnRun
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.ReorgRenew

/-!
  # Adding a block to the back of a list on x86-64

  The second list of getReorganizeNodes has the blocks of the best chain that the
  reorganization detaches. Each block goes to the back of the list.

  Checked claims:
  * `leads_pushBack`: `PushBack` adds the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Activation Constant Fresh Given elements live_same mem_elements same_all same_off same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {g : Flags} {fs : Word}
  {i v D L f a : Word} {e : Nat} {new X : List (Word × Nat)} {xs vs : List Word}

set_option maxRecDepth 65536 in
/-- `PushBack` adds the node at `a` to the list at `D`. -/
theorem leads_pushBack (rt : Runtime G)
    (elem : Constant S btcdAMD64ElementTypeBase btcdAMD64ElementType)
    (code : Linked G.p BtcdBestAMD64.image m)
    (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new (e + G.fee) X D xs vs r m)
    (now_ : readLE m (u 4 + 18446744073709551560#64) 8 = a) :
    Leads G.p G.lib ⟨0x7a78fc#64, r, g, m, fs⟩ fun t => t.pc = 0x7a78d9#64 ∧ t.fsBase = fs ∧ ∃ x,
      ReorgWalk G S A u i v D L f new e X D (xs ++ [x]) (vs ++ [a]) t.regs t.mem ∧ t.regs 1 = a ∧
        (∀ s ∈ X, Same s m t.mem) ∧ Same (L, 48) m t.mem := by
  obtain ⟨⟨now, mid, set, slots⟩, pool, list, far, owned, fresh⟩ := id walk
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  simp only [subLiteral] at top base saved
  obtain ⟨detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, -, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  have still := now.world.still
  delta reorgHolds reorgWrites at now pool
  have first := list.first
  have last := list.last
  have size : readLE S.start 0xa685c0#64 8 = 40#64 := elem.read 0 8 40 (by decide)
  have own : Within S.I (0xa685c0#64, 48) := elem.own
  have some : xs.headD D ≠ 0#64 := by
    cases xs with
    | nil => exact some₁
    | cons x _ => exact list.some x (.head _)
  have flag := rt.flag
  have head : Owned (reads G.p) (writes G.p) 8 (xs.getLastD D, 40) := by
    obtain rfl | ⟨ys, y, rfl⟩ := xs.eq_nil_or_concat'
    · exact (by region : Owned (reads G.p) (writes G.p) 8 (D, 40))
    · rw [List.getLastD_concat]
      exact owned _ (mem_elements (by simp))
  have living := now.live
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  have was := pool
  have able := now.able
  xgo_keep pool rt.newObject S _ _ _ _ 40 8 with y heap ⟨made, mine, zeros⟩
  replace pool := pool.cons_stores was able (by region) made
  have near : ∀ s ∈ X ++ elements xs, Apart (y 0, 40) s := fun s mem =>
    (pool.away s mem _ (.head _)).symm
  have all := bytes
  clear bytes
  have top' : Same (D, 48) m heap := by region
  xgo_run
  xgo_meet_keep pool 0x7a7976 [0, 1 ↦ a] with q₁ heap
  replace all := same_all all bytes
  xgo_run
  xgo_meet_keep pool 0x7a7997 [0, 1 ↦ a, 2 ↦ xs.getLastD D] with q₂ heap
  replace all := same_all all bytes
  obtain ⟨end_, rest, slot, parts, off, apart, grown⟩ := list.back (x := y 0)
    (away_cons (by region) fun s mem => near s (List.mem_append_right _ mem))
    (made.ne_zero (by decide))
  have off₁ : Away (xs.getLastD D, 8) [(D + 8#64, 40), (y 0, 40), (L, 48), (v, 4),
      (i + 24#64, 24), (i + 56#64, 8), (u 4, 8), (u 4 + 8#64, 16),
      (u 4 + 18446744073709551520#64, 96)] := by
    refine away_cons (off _ (by simp)) ?_
    repeat' first | exact away_nil | refine away_cons ?_ ?_
    all_goals exact link_apart slot (by region) fun s mem =>
      pool.away s (List.mem_append_right _ mem) _ (by simp)
  have still := now.world.still
  have beyond : readLE heap (xs.getLastD D) 8 = D :=
    ((link_same slot (by region) fun s mem => all s (List.mem_append_right _ mem)).read .refl).trans
      end_
  xgo_run
  xgo_meet_keep pool 0x7a79ba [0, 1 ↦ a, 2 ↦ xs.getLastD D, 6 ↦ D] with q₃ heap
  replace all := same_all all bytes
  xgo_run
  refine leads_name (fun mid => Linked G.p BtcdBestAMD64.image mid ∧ (readLE mid (xs.getLastD D) 8 =
      y 0 ∧
    readLE mid (D + 8#64) 8 = xs.getLastD D ∧
    readLE mid (D + 40#64) 8 = readLE m (D + 40#64) 8 ∧
    readLE mid (y 0) 8 = D ∧ readLE mid (y 0 + 8#64) 8 = xs.getLastD D ∧
    readLE mid (y 0 + 24#64) 8 = btcdAMD64NodePointerTypeBase ∧
    readLE mid (y 0 + 32#64) 8 = a ∧ (xs ≠ [] → readLE mid D 8 = readLE m D 8)) ∧
    ReorgSlots u i v D L f mid ∧ Same (L, 48) m mid ∧ Same (i + 56#64, 8) m mid ∧
    Changes [(xs.getLastD D, 8), (y 0, 40)] heap mid) ⟨code, ?_, ?_, ?_, ?_, ?_⟩
    fun mid ⟨code, ⟨two, last', count, next, prev, type, value, front⟩, slots, other,
      index, wrote⟩ => ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun some => ?_⟩
    on_goal 8 => have := apart some
    all_goals simp only [readMemory]
    rfl
  · exact slots.same (by region) (by region) (slots.free.same (by region))
      (by simp only [readMemory])
  · region
  · region
  · region
  have cover : Covered [(xs.getLastD D, 8), (y 0, 40)] (((y 0, 40) :: reorgWrites u i v D L) ++
      (X ++ elements xs)) := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩
    obtain ⟨q, mem, part⟩ := slot _ (.head _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp, part⟩
    · exact ⟨q, List.mem_append_right _ (List.mem_append_right _ mem), part⟩
  obtain ⟨now, pool⟩ := now.commit pool (wrote.parts cover)
  have still := now.world.still
  xgo_meet_keep pool 0x7a78cd [0, 1 ↦ a, 2 ↦ D, 6 ↦ D] with q₄ heap
  xgo_run 633
  have beyond : readLE heap (xs.getLastD D) 8 = y 0 :=
    ((link_same slot (by region) fun s mem =>
      bytes s (List.mem_append_right _ mem)).read .refl).trans two
  have front' : xs ≠ [] → readLE heap D 8 = readLE m D 8 := fun some =>
    ((by region : Same (D, 48) mid heap).read (by region)).trans (front some)
  refine leads_name (fun final => (readLE final (xs.getLastD D) 8 = y 0 ∧
    readLE final (D + 8#64) 8 = y 0 ∧
    readLE final (D + 40#64) 8 = readLE m (D + 40#64) 8 + 1#64 ∧
    readLE final (y 0) 8 = D ∧ readLE final (y 0 + 8#64) 8 = xs.getLastD D ∧
    ElementAt final D (y 0) a ∧ (xs ≠ [] → readLE final D 8 = readLE m D 8)) ∧
    ReorgSlots u i v D L f final ∧ Same (L, 48) mid final ∧ Same (i + 56#64, 8) mid final ∧
    Changes [(D + 8#64, 40), (y 0, 40)] heap final) ⟨?_, ?_, ?_, ?_, ?_⟩
    fun final ⟨⟨two, last, count, next, prev, value, front⟩, slots, other', index', wrote'⟩ => ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun some => ?_⟩
    on_goal 9 => refine Eq.trans ?_ (front' some)
    all_goals simp only [readMemory]
  · exact slots.same (by region) (by region) (slots.free.same (by region))
      (by have := slots.free'; simp only [readMemory])
  · region
  · region
  · region
  have fresh' : Fresh G.base A.mem heap [] (y 0, 40) :=
    (made.chain (old' := []) (fun _ mem => (nomatch mem)) fun x use => by
      rw [live_same (m := m) able (by region)]
      exact living x use).last (now.held _ (.head _))
  have near' (s : Word × Nat) (mem : s ∈ X ++ elements xs) : Apart s (D + 8#64, 40) :=
    (pool.away s mem (D, 48) (by simp)).mono_right (by region)
  have old (s : Word × Nat) (mem : s ∈ X ++ elements xs) (off : Apart s (xs.getLastD D, 8)) :
      Same s m final :=
    same_trans (all s mem) <| same_trans
      (same_off wrote (away_cons off (away_cons (near s mem).symm away_nil))) <| same_trans
        (bytes s mem) (same_off wrote' (away_cons (near' s mem)
          (away_cons (near s mem).symm away_nil)))
  have clear (s : Word × Nat) (mem : s ∈ X) : Apart s (xs.getLastD D, 8) :=
    (link_apart slot (pool.away s (List.mem_append_left _ mem) (D, 48) (by simp)).symm
      fun q one => far q one s mem).symm
  replace now := now.less (fun t mem => ⟨t, mem, .refl⟩) (fun t mem => ⟨t, mem, .refl⟩)
    (fun t mem => ⟨t, mem, .refl⟩) le_rfl (Nat.add_sub_cancel e G.fee).ge
  refine .done ⟨rfl, rfl, y 0, ReorgWalk.renew (more := [(y 0, 40)]) now pool wrote' ?_ ?_ slots
    ?_ (grown final a ?_ two last count next prev value front) ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨⟨(D, 48), by simp, by region⟩,
      List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩
  · exact same_trans set (same_trans index (same_trans (by region) index'))
  · xgo_midway
  · intro t mem
    obtain ⟨q, one, part⟩ := parts t mem
    have whole := List.mem_append_right X one
    refine same_trans (fun x hit => all q whole x (part x hit)) <| same_trans
      (same_off wrote (away_cons (off t (.tail _ mem)).symm
        (away_cons ((near q whole).symm.mono part) away_nil))) <| same_trans
          (fun x hit => bytes q whole x (part x hit)) (same_off wrote'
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
  · assumption
  · exact fun s mem => old s (List.mem_append_left _ mem) (clear s mem)
  · exact same_trans other (same_trans (by region) other')

end BtcLean.Impl.ISA.X86.Chain
