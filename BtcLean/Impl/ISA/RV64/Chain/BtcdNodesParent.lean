import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdMarkInvalid
import BtcLean.Impl.ISA.RV64.Chain.ReorgPath
import BtcLean.Impl.ISA.RV64.Chain.ReorgRenew

/-!
  # The parent of the new block in btcd's getReorganizeNodes

  Checked claims:
  * `leads_nodesParent`: the function reads the status of the parent.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {i v D L f a d : Word} {new X old ks hs : List (Word × Nat)} {e : Nat} {xs vs : List Word}
  {V : IndexView} {K : Finset Word}

set_option maxRecDepth 65536 in
/-- The function reads the status of the parent. If it is invalid, the run goes to
the call that marks the new block. -/
theorem leads_nodesParent (code : Linked G.p BtcdBestRV64.image m)
    (index : Linked G.p BtcdIndexRV64.image m) (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L xs vs r m) (mem : (a + 112#64, 1) ∈ X)
    (up : readLE S.start (u 11) 8 = a) (own : Within S.I (u 11, 8))
    (link_ : Shown G.p.readable 8 (u 11, 8)) (byte : Shown G.p.readable 1 (a + 112#64, 1)) :
    Leads G.p G.lib ⟨0x2dc716#64, r, m⟩ fun t =>
      (Clean m a ∧ t.pc = 0x2dc72e#64 ∨ ¬Clean m a ∧ t.pc = 0x2dc742#64) ∧
        ReorgWalk G S A u i v D L f new e X L xs vs t.regs t.mem ∧ (∀ s ∈ X, Same s m t.mem) ∧
          Same (D, 48) m t.mem := by
  obtain ⟨⟨now, top, thread, set, slots⟩, pool, list', far, owned, fresh⟩ := id walk
  obtain ⟨back, detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, thread', site, frame, spill, detach', attach', away, away₁, away₂, away₅, away₃,
    away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have readers : readLE m (i + 40#64) 4 = 0#64 := by
    simpa only [BitVec.add_assoc, addLiterals] using free.2.1
  have still := now.world.still
  have skirts := now.skirts
  have mem' := List.mem_append_left (elements xs) mem
  delta reorgHolds reorgWrites at now pool
  go_run
  refine leads_readStatus now pool index ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_14 =>
    go_next q heap ⟨pool, bytes, status, free⟩
    have lock : LockAt heap (i + 24#64) 0#64 0#64 0#64 := by
      have one : Same (i + 24#64, 4) m heap := by region
      have two : Same (i + 44#64, 4) m heap := by region
      exact ⟨(one.read (by region)).trans slots.free.1,
        by simpa only [BitVec.add_assoc, addLiterals] using free,
        (two.read (by region)).trans slots.free.2.2⟩
    replace walk := walk.keep now pool bytes (by region) (by region) (slots.same (by region)
      (by region) (by region) lock (by simp only [readMemory])) ‹_› ‹_›
    have empty : Same (D, 48) m heap := by region
    have old (s : Word × Nat) (mem : s ∈ X) := bytes s (List.mem_append_left _ mem)
    go_run
    refine leads_branch (fun clean => .done ⟨.inl ⟨clean, rfl⟩, ?_, old, empty⟩)
      fun bad => .done ⟨.inr ⟨bad, rfl⟩, ?_, old, empty⟩
    all_goals
      refine { walk with state := { walk.state with top := ?_, thread := ?_ } }
      all_goals simp only [↓readPut]
  all_goals go_side

set_option maxRecDepth 65536 in
/-- The function marks the new block, because its parent is invalid. -/
theorem leads_nodesMark (lib : IndexLibrary G V) (code : Linked G.p BtcdBestRV64.image m)
    (locks : Linked G.p BtcdLockRV64.image m) (index : Linked G.p BtcdIndexRV64.image m)
    (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new (e + V.total K.card) (ks ++ hs) L [] [] r m)
    (mark : Marking G S A V i d old ks hs K m) (mem : (u 11 + 112#64, 1) ∈ ks) :
    Leads G.p G.lib ⟨0x2dc742#64, r, m⟩ fun t => t.pc = 0x2dc750#64 ∧ Same (D, 48) m t.mem ∧
      (∀ s ∈ ks, s ≠ (u 11 + 112#64, 1) → Same s m t.mem) ∧
      readLE t.mem (u 11 + 112#64) 1 = (readLE m (u 11 + 112#64) 1 ||| 8#64) &&& 0xff#64 ∧
      ∃ hs', ReorgWalk G S A u i v D L f new e (ks ++ hs') L [] [] t.regs t.mem ∧
        Marking G S A V i d old ks hs' (insert (u 11) K) t.mem := by
  obtain ⟨⟨now, top, thread, set, slots⟩, pool, list', far, owned, fresh⟩ := id walk
  obtain ⟨back, detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, thread', site, frame, spill, detach', attach', away, away₁, away₂, away₅, away₃,
    away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have still := now.world.still
  have skirts := now.skirts
  rw [show ks ++ hs ++ elements [] = ks ++ hs from List.append_nil _] at pool
  delta reorgHolds reorgWrites at now pool
  have set' : readLE m (i + 56#64) 8 = d := (set.read .refl).trans mark.set
  obtain ⟨part₂, part₁⟩ := pool.split
  have single : ∀ t ∈ ks, t ≠ (u 11 + 112#64, 1) → Apart t (u 11 + 112#64, 1) :=
    fun t one => mark.single t one _ mem
  have byte := mark.bytes _ mem
  go_run
  refine leads_writeStatus lib now part₁ part₂ mark.apart ?_ ?_ ?_ ?_ ?_ mark.marks ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_21 =>
    go_next q heap ⟨part₂, others, byte, lock, hs', ⟨part₁, apart', fresh'⟩, marks⟩
    have empty' : Same (D, 48) m heap := by region
    have index' : Same (i + 56#64, 8) A.mem heap := same_trans set (by region)
    have object : Same (L, 48) m heap := by region
    have slots := slots.same (heap := heap) (by region) (by region) (by region) lock
      (by simp only [readMemory])
    refine .done ⟨rfl, empty', others, byte, hs', ⟨⟨?_, by assumption, by assumption, index',
      slots⟩, ?_, list'.same object fun _ mem => (nomatch mem), fun _ mem => (nomatch mem),
      fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩, ⟨mark.single, mark.bytes, apart',
        mark.set, marks, fun s mem => (fresh' s mem).trace mark.fresh⟩⟩
    · exact now.less (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl (Nat.add_sub_cancel e _).ge
    · rw [show ks ++ hs' ++ elements [] = ks ++ hs' from List.append_nil _]
      exact part₂.join part₁
  case refine_6 => exact free.same (by region)
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
