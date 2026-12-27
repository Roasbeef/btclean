import BtcLean.Impl.ISA.X86.Chain.BtcdUnlink

/-!
  # The blocks above an invalid block on x86-64

  If a block of the new branch is known to be invalid, then getReorganizeNodes
  empties the list of the blocks above it. Each of them gets the status flag
  for a block with an invalid ancestor.

  Checked claims:
  * `leads_markInvalid`: the list becomes empty, and each block in it gets the
    flag.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Fresh Given IndexView Pool elements same_trans)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {u r : Nat → Word}
  {g : Flags} {fs : Word}
  {m : Memory} {i v D L f a d : Word} {e c : Nat} {new ks hs old : List (Word × Nat)}
  {xs vs : List Word} {K : Finset Word}

/-- The status bytes `ks` of some nodes and the set of changed nodes in `hs`. The
set has the nodes `K`. -/
structure Marking (G : Program) (S : Given) (A : Activation) (V : IndexView) (i d : Word)
    (old ks hs : List (Word × Nat)) (K : Finset Word) (m : Memory) : Prop where
  /-- The status bytes are different ones. -/
  single : ∀ s ∈ ks, ∀ t ∈ ks, s ≠ t → Apart s t
  /-- They can be written. -/
  bytes : ∀ s ∈ ks, Owned (reads G.p) (writes G.p) 1 s
  /-- The set does not overlap them. -/
  apart : ∀ s ∈ hs, Away s ks
  /-- The index points to the set. -/
  set : readLE A.mem (i + 56#64) 8 = d
  /-- The set. -/
  marks : V.marks m d hs K
  /-- Its storage is new or part of the old storage. -/
  fresh : ∀ s ∈ hs, Fresh G.base A.mem m old s

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem leads_markStep (rt : Runtime G) (lib : IndexLibrary G V)
    (code : Linked G.p BtcdBestAMD64.image m)
    (locks : Linked G.p BtcdLockAMD64.image m) (index : Linked G.p BtcdIndexAMD64.image m)
    (fr : ReorgFrame G S A u i v D L) {x : Word}
    (walk : ReorgWalk G S A u i v D L f new (e + V.total K.card) (ks ++ hs) L (x :: xs) (a :: vs) r
      m)
    (mark : Marking G S A V i d old ks hs K m) (mem : (a + 112#64, 1) ∈ ks)
    (at_ : r 2 = x) (list : r 3 = L) :
    Leads G.p G.lib ⟨0x7a4a20#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧ t.pc = 0x7a4a20#64 ∧
      t.regs 3 = L ∧
      t.regs 2 = xs.headD 0#64 ∧ Same (D, 48) m t.mem ∧
      (∀ s ∈ ks, s ≠ (a + 112#64, 1) → Same s m t.mem) ∧
      readLE t.mem (a + 112#64) 1 = (readLE m (a + 112#64) 1 ||| 8#64) &&& 0xff#64 ∧
      ∃ hs', ReorgWalk G S A u i v D L f new e (ks ++ hs') L xs vs t.regs t.mem ∧
        Marking G S A V i d old ks hs' (insert a K) t.mem := by
  have owned := walk.owned
  have lone : Away (x, 40) (reorgHolds u i v D L) :=
    walk.pool.away (x, 40) (List.mem_append_right _ (.head _))
  refine leads_then (out := fun q heap => Unlinked G S A u i v D L f new _ (ks ++ hs) x a xs vs m fs
    ⟨0x7a49ee#64, q, g, heap, fs⟩) ((leads_unlink rt code fr walk at_ list).bind fun t both =>
      .done ⟨both.2.1, both.1, rfl, rfl, both.2.2⟩) fun q g start out frozen => ?_
  obtain ⟨-, -, same, empty, at_, next, value, walk⟩ := out
  dsimp only at same empty at_ next value walk
  have mine : Owned (reads G.p) (writes G.p) 8 (x, 40) := owned _ (.head _)
  x_transport frozen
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
  delta reorgHolds reorgWrites at now pool lone
  xgo_run
  have mem' : (a + 112#64, 1) ∈ ks ++ elements xs := List.mem_append_left _ mem
  have part₁ := pool.sub (ks := hs) fun s mem =>
    List.mem_append_left _ (List.mem_append_right _ mem)
  have part₂ := pool.sub (ks := ks ++ elements xs) fun s mem => by
    simp only [List.mem_append] at mem ⊢; tauto
  have set' : readLE start (i + 56#64) 8 = d := (set.read .refl).trans mark.set
  have single : ∀ t ∈ ks ++ elements xs, t ≠ (a + 112#64, 1) → Apart t (a + 112#64, 1) := by
    intro t mem₁ other
    rcases List.mem_append.mp mem₁ with mem₁ | mem₁
    · exact mark.single t mem₁ _ mem other
    · exact far t mem₁ _ (List.mem_append_left _ mem)
  have marks := lib.marks_same mark.marks fun s mem => same s (List.mem_append_right _ mem)
  have apart : ∀ s ∈ hs, Away s (ks ++ elements xs) := fun s mem t one =>
    (List.mem_append.mp one).elim (mark.apart s mem t) fun one =>
      (far t one s (List.mem_append_right _ mem)).symm
  refine leads_writeStatus lib now part₁ part₂ apart ?_ ?_ ?_ ?_ ?_ marks ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_5 =>
    xgo_side
  case refine_6 => exact free.same (by region)
  case refine_10 => exact mark.bytes _ mem
  case refine_27 =>
    xgo_next q heap ⟨part₂, others, byte, lock, hs', ⟨part₁, apart', fresh'⟩, marks⟩
    have empty' : Same (D, 48) m heap := same_trans empty (by region)
    have index' : Same (i + 56#64, 8) A.mem heap := same_trans set (by region)
    have object : Same (L, 48) start heap := by region
    have slots := slots.same (heap := heap) (by region) (by region) lock
      (by simp only [readMemory])
    xgo_run 992
    have kept (s : Word × Nat) (mem₁ : s ∈ elements xs) : Same s start heap :=
      others s (List.mem_append_right _ mem₁) fun eq =>
        absurd (congrArg Prod.snd eq) (by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp mem₁
          simp)
    have pool : Pool G.base S A (u 4 + 18446744073709551520#64) (reorgHolds u i v D L)
        (ks ++ hs' ++ elements xs) heap :=
      (part₂.sub fun s mem => List.mem_append_left _ mem).join part₁ |>.join
        (part₂.sub fun s mem => List.mem_append_right _ mem)
    refine .done ⟨rfl, rfl, ?_, ?_, empty', fun s mem₁ other => same_trans
      (same s (List.mem_append_left _ mem₁)) (others s (List.mem_append_left _ mem₁) other), ?_,
      hs', ⟨⟨?_, ?_, index', slots⟩, pool, list'.same object kept, fun s mem t one => ?_,
        owned, fun s mem => (fresh s mem).last (pool.held s (List.mem_append_right _ mem))⟩,
      ⟨mark.single, mark.bytes, fun s mem t one => apart' s mem t (List.mem_append_left _ one),
        mark.set, marks, fun s mem => (fresh' s mem).trace mark.fresh⟩⟩
    · simp only [↓readPut]
    · simp only [↓readPut]
    · rw [byte, (same _ (List.mem_append_left _ mem)).read .refl]
    · exact now.less (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl (Nat.add_sub_cancel e _).ge
    · xgo_midway
    · rcases List.mem_append.mp one with one | one
      · exact far s mem t (List.mem_append_left _ one)
      · exact (apart' t one s (List.mem_append_right _ mem)).symm
  all_goals xgo_side

/-- The loop removes all blocks from the list. -/
theorem leads_markInvalid (rt : Runtime G) (lib : IndexLibrary G V)
    (code : Linked G.p BtcdBestAMD64.image m)
    (locks : Linked G.p BtcdLockAMD64.image m) (index : Linked G.p BtcdIndexAMD64.image m)
    (fr : ReorgFrame G S A u i v D L) {N : Nat} (few : K.card + vs.length ≤ N)
    (walk : ReorgWalk G S A u i v D L f new (e + vs.length * V.total N) (ks ++ hs) L xs vs r m)
    (mark : Marking G S A V i d old ks hs K m) (mem : ∀ a ∈ vs, (a + 112#64, 1) ∈ ks)
    (nodup : vs.Nodup) (at_ : r 2 = xs.headD 0#64) (list : r 3 = L) :
    Leads G.p G.lib ⟨0x7a4a20#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧ t.pc = 0x7a4ace#64 ∧
      t.regs 3 = L ∧
      Same (D, 48) m t.mem ∧ (∀ s ∈ ks, (∀ a ∈ vs, s ≠ (a + 112#64, 1)) → Same s m t.mem) ∧
      (∀ a ∈ vs, readLE t.mem (a + 112#64) 1 = (readLE m (a + 112#64) 1 ||| 8#64) &&& 0xff#64) ∧
      ∃ hs', ReorgWalk G S A u i v D L f new e (ks ++ hs') L [] [] t.regs t.mem ∧
        Marking G S A V i d old ks hs' (K ∪ vs.toFinset) t.mem := by
  induction vs generalizing xs hs K r g m with
  | nil =>
    obtain rfl : xs = [] := by cases walk.list.values; rfl
    rw [List.length_nil, Nat.zero_mul, Nat.add_zero] at walk
    have still := walk.state.now.world.still
    rw [List.headD_nil] at at_
    xgo_run 1166
    refine .done ⟨rfl, rfl, list, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ mem => (nomatch mem),
      hs, walk, ?_⟩
    rwa [List.toFinset_nil, Finset.union_empty]
  | cons a vs ih =>
    obtain ⟨x, xs, rfl⟩ : ∃ x ys, xs = x :: ys := by
      cases walk.list.values with | cons _ _ => exact ⟨_, _, rfl⟩
    have less : V.total K.card ≤ V.total N := lib.mono (by omega)
    rw [List.length_cons] at few
    refine ((leads_markStep (e := e + vs.length * V.total N) rt lib code locks index fr
      (walk.cheaper (by rw [List.length_cons, Nat.succ_mul]; omega)) mark (mem a (.head _)) at_
      list).frozen G.keep).bind fun t both => ?_
    obtain ⟨_, q, g', heap, seg⟩ := t
    obtain ⟨⟨rfl, rfl, list, at_, empty, others, byte, hs', walk, mark⟩, frozen⟩ := both
    change Frozen (user G.p) m heap at frozen
    x_transport frozen
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    have differ (b : Word) (one : b ∈ vs) : (b + 112#64, 1) ≠ (a + 112#64, 1) := fun eq =>
      fresh ((BitVec.add_left_inj _).mp (congrArg Prod.fst eq) ▸ one)
    refine (ih (m := heap) (r := q) code locks index
      (by have := Finset.card_insert_le a K; omega) walk mark (fun b one => mem b (.tail _ one))
      nodup at_ list).bind fun t ⟨tls, pc, list, empty', others', bytes, hs'', walk, mark⟩ => .done
        ⟨tls, pc, list, same_trans empty empty', fun s one other => same_trans
          (others s one (other a (.head _)))
          (others' s one fun b two => other b (.tail _ two)), List.forall_mem_cons.mpr
            ⟨?_, fun b one => ?_⟩, hs'', walk, ?_⟩
    · rw [(others' _ (mem a (.head _)) fun b one => (differ b one).symm).read .refl, byte]
    · rw [bytes b one, (others _ (mem b (.tail _ one)) (differ b one)).read .refl]
    · rwa [List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]

end BtcLean.Impl.ISA.X86.Chain
