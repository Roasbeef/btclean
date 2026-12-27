import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.RV64.Chain.ReorgPath
import BtcLean.Impl.ISA.X86.Chain.BtcdMarkInvalid
import BtcLean.Impl.ISA.X86.Chain.CleanByte
import BtcLean.Impl.ISA.X86.Chain.ReorgRenew

/-!
  # The parent of the new block in btcd's getReorganizeNodes on x86-64

  Checked claims:
  * `leads_nodesParent`: the function reads the status of the parent.
  * `leads_nodesMark`: the function marks the new block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Given IndexView elements same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {g : Flags} {fs : Word}
  {i v D L f a d : Word} {new X old ks hs : List (Word × Nat)} {e : Nat} {xs vs : List Word}
  {V : IndexView} {K : Finset Word}

set_option maxRecDepth 65536 in
/-- The function reads the status of the parent. If it is invalid, the run goes to
the call that marks the new block. -/
theorem leads_nodesParent (code : Linked G.p BtcdBestAMD64.image m)
    (index : Linked G.p BtcdIndexAMD64.image m) (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L xs vs r m) (mem : (a + 112#64, 1) ∈ X)
    (up : readLE S.start (u 3) 8 = a) (own : Within S.I (u 3, 8))
    (link_ : Shown (reads G.p) 8 (u 3, 8)) (byte : Shown (reads G.p) 1 (a + 112#64, 1)) :
    Leads G.p G.lib ⟨0x7a46c0#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧
      (Clean m a ∧ t.pc = 0x7a46dd#64 ∨ ¬Clean m a ∧ t.pc = 0x7a46ff#64) ∧
        ReorgWalk G S A u i v D L f new e X L xs vs t.regs t.mem ∧ (∀ s ∈ X, Same s m t.mem) ∧
          Same (D, 48) m t.mem := by
  obtain ⟨⟨now, mid, set, slots⟩, pool, list', far, owned, fresh⟩ := id walk
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  simp only [subLiteral] at top base saved
  obtain ⟨detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, site, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  have readers : readLE m (i + 40#64) 4 = 0#64 := by
    simpa only [BitVec.add_assoc, addLiterals] using free.2.1
  have still := now.world.still
  have skirts := now.skirts
  have mem' := List.mem_append_left (elements xs) mem
  delta reorgHolds reorgWrites at now pool
  xgo_run
  refine leads_readStatus now pool index ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_18 =>
    xgo_next q heap ⟨pool, bytes, status, free⟩
    have lock : LockAt heap (i + 24#64) 0#64 0#64 0#64 := by
      have one : Same (i + 24#64, 4) m heap := by region
      have two : Same (i + 44#64, 4) m heap := by region
      exact ⟨(one.read (by region)).trans slots.free.1,
        by simpa only [BitVec.add_assoc, addLiterals] using free,
        (two.read (by region)).trans slots.free.2.2⟩
    replace walk := walk.keep now pool bytes (by region) (by region) (slots.same (by region)
      (by region) lock (by simp only [readMemory])) (by xgo_midway)
    have empty : Same (D, 48) m heap := by region
    have old (s : Word × Nat) (mem : s ∈ X) := bytes s (List.mem_append_left _ mem)
    xgo_run
    refine leads_branch (fun clean => .done ⟨rfl, .inl ⟨clean_byte.mp clean, rfl⟩, ?_, old, empty⟩)
      fun bad => .done ⟨rfl, .inr ⟨fun no => bad (clean_byte.mpr no), rfl⟩, ?_, old, empty⟩
    all_goals
      refine { walk with state := { walk.state with mid := ?_ } }
      xgo_midway
  all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The function marks the new block, because its parent is invalid. -/
theorem leads_nodesMark (lib : IndexLibrary G V) (code : Linked G.p BtcdBestAMD64.image m)
    (locks : Linked G.p BtcdLockAMD64.image m) (index : Linked G.p BtcdIndexAMD64.image m)
    (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new (e + V.total K.card) (ks ++ hs) L [] [] r m)
    (mark : Marking G S A V i d old ks hs K m) (mem : (u 3 + 112#64, 1) ∈ ks) :
    Leads G.p G.lib ⟨0x7a46ff#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧ t.pc = 0x7a471a#64 ∧ Same
      (D, 48) m t.mem ∧
      (∀ s ∈ ks, s ≠ (u 3 + 112#64, 1) → Same s m t.mem) ∧
      readLE t.mem (u 3 + 112#64) 1 = (readLE m (u 3 + 112#64) 1 ||| 8#64) &&& 0xff#64 ∧
      ∃ hs', ReorgWalk G S A u i v D L f new e (ks ++ hs') L [] [] t.regs t.mem ∧
        Marking G S A V i d old ks hs' (insert (u 3) K) t.mem := by
  obtain ⟨⟨now, mid, set, slots⟩, pool, list', far, owned, fresh⟩ := id walk
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  simp only [subLiteral] at top base saved
  obtain ⟨detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, site, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  have still := now.world.still
  have skirts := now.skirts
  rw [show ks ++ hs ++ elements [] = ks ++ hs from List.append_nil _] at pool
  delta reorgHolds reorgWrites at now pool
  have set' : readLE m (i + 56#64) 8 = d := (set.read .refl).trans mark.set
  obtain ⟨part₂, part₁⟩ := pool.split
  have single : ∀ t ∈ ks, t ≠ (u 3 + 112#64, 1) → Apart t (u 3 + 112#64, 1) :=
    fun t one => mark.single t one _ mem
  have byte := mark.bytes _ mem
  xgo_run
  refine leads_writeStatus lib now part₁ part₂ mark.apart ?_ ?_ ?_ ?_ ?_ mark.marks ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_27 =>
    xgo_next q heap ⟨part₂, others, byte, lock, hs', ⟨part₁, apart', fresh'⟩, marks⟩
    have empty' : Same (D, 48) m heap := by region
    have index' : Same (i + 56#64, 8) A.mem heap := same_trans set (by region)
    have object : Same (L, 48) m heap := by region
    have slots := slots.same (heap := heap) (by region) (by region) lock
      (by simp only [readMemory])
    refine .done ⟨rfl, rfl, empty', others, byte, hs', ⟨⟨?_, by xgo_midway, index',
      slots⟩, ?_, list'.same object fun _ mem => (nomatch mem), fun _ mem => (nomatch mem),
      fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩, ⟨mark.single, mark.bytes, apart',
        mark.set, marks, fun s mem => (fresh' s mem).trace mark.fresh⟩⟩
    · exact now.less (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl (Nat.add_sub_cancel e _).ge
    · rw [show ks ++ hs' ++ elements [] = ks ++ hs' from List.append_nil _]
      exact part₂.join part₁
  case refine_6 => exact free.same (by region)
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
