import BtcLean.Impl.ISA.RV64.Chain.ReorgFork
import BtcLean.Impl.ISA.X86.Chain.BtcdAttach
import BtcLean.Impl.ISA.X86.Chain.BtcdDetach
import BtcLean.Impl.ISA.X86.Chain.BtcdNodesFork
import BtcLean.Impl.ISA.X86.Chain.BtcdNodesParent
import BtcLean.Impl.ISA.X86.Chain.BtcdNodesStart
import BtcLean.Impl.ISA.X86.Chain.Go.Weaken
import BtcLean.Impl.ISA.X86.Chain.NodesMarked

/-!
  # btcd's getReorganizeNodes on x86-64

  btcd calls this function when a side chain has more work than the main chain.
  It returns the blocks to detach and the blocks to attach. It stops at a block
  that is known to be invalid, and marks all blocks above it.

  Checked claims:
  * `leads_reorganizeNodes`: the function returns the nodes above the fork of
    both chains, or it marks the nodes above an invalid one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able BestSite Constant ChainAt Fresh Given IndexView Lasting ViewIn back elements same_all
      same_trans shown_prefix)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r q u : Nat → Word} {m heap : Memory}
  {g : Flags} {fs : Word}
  {i v D L f d p t b : Word} {ks hs hs' X : List (Word × Nat)} {K : Finset Word}
  {e cost cap c j n k : Nat} {xs ys vs ws : List Word} {a l : List BlockHeader}

/-- The number of heap bytes that the function may use. The new chain has `n`
blocks above the fork, and the old chain has `k`. The set of changed nodes has `s`
elements. -/
def nodesCost (G : Program) (V : IndexView) (s n k : Nat) : Nat :=
  (n + 1) * V.total (s + n) + k * G.fee + n * G.fee + 2 * G.fee

/-- Both lists are new. -/
theorem new_lists (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S (nodesCall u i v X cost m) u i v D L f [(D, 48), (L, 48)] e
      (X ++ elements xs) D ys vs q heap) (two : ListAt heap L xs ws)
    (fresh : ∀ s ∈ elements xs, Fresh G.base m heap [] s)
    (owned : ∀ s ∈ elements xs, Owned (reads G.p) (writes G.p) 8 s) :
    NewLists G m heap D L ys xs vs ws := by
  have made := walk.state.now.made
  have pool := walk.pool
  refine ⟨walk.list, two, fun s mem => ?_, fun s mem => ?_, fun s mem => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem <;> rcases List.mem_cons.mp mem with rfl | mem
    · exact made _ (.head _)
    · exact walk.fresh s mem
    · exact made _ (.tail _ (.head _))
    · exact fresh s mem
  · rcases List.mem_append.mp mem with mem | mem <;> rcases List.mem_cons.mp mem with rfl | mem
    · exact fr.detach
    · exact walk.owned s mem
    · exact fr.attach
    · exact owned s mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · refine away_cons (fr.away₄ _ (.head _)) fun t one => (pool.away t (List.mem_append_left _
        (List.mem_append_right _ one)) _ (by simp)).symm
    · exact away_cons (pool.away s (List.mem_append_right _ mem) _ (by simp)) fun t one =>
        walk.far s mem t (List.mem_append_right _ one)

/-- The state behind the loop that marks the nodes. -/
theorem nodes_marked (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S (nodesCall u i v X cost m) u i v D L f [(D, 48), (L, 48)] e
      (ks ++ hs') L [] [] q heap)
    (mark : Marking G S (nodesCall u i v X cost m) V i d hs ks hs'
      (K ∪ (climb S b j).toFinset) heap) (empty : ListAt heap D [] [])
    (bad : ¬Clean m (back S b j))
    (marked : ∀ x ∈ climb S b j,
      readLE heap (x + 112#64) 1 = (readLE m (x + 112#64) 1 ||| 8#64) &&& 0xff#64)
    (other : ∀ s ∈ ks, (∀ x ∈ climb S b j, s ≠ (x + 112#64, 1)) → Same s m heap) :
    NodesMarked G S V b d ks hs K m heap D L j := by
  have made := walk.state.now.made
  refine ⟨bad, marked, other, ⟨hs', mark.marks, fun s mem => ⟨mark.fresh s mem, mark.apart s mem,
    fun t one => walk.pool.away s (List.mem_append_left _ (List.mem_append_right _ mem)) t ?_⟩⟩,
      empty, walk.list, List.forall_mem_cons.mpr ⟨made _ (.head _), List.forall_mem_singleton.mpr
        (made _ (.tail _ (.head _)))⟩, List.forall_mem_cons.mpr ⟨fr.detach,
          List.forall_mem_singleton.mpr fr.attach⟩, List.forall_mem_singleton.mpr
            (away_cons (fr.away₄ _ (.head _)) away_nil)⟩
  rcases List.mem_cons.mp one with rfl | one
  · simp
  · simp [List.mem_singleton.mp one]

set_option maxRecDepth 65536 in
/-- `getReorganizeNodes` returns the nodes from the tip down to the fork and the
nodes from the fork up to the new block. If a block of the new chain is known to be
invalid, it marks the blocks above it and returns empty lists. -/
theorem leads_reorganizeNodes (rt : Runtime G) (lib : IndexLibrary G V)
    (type : Constant S btcdAMD64ListTypeBase btcdAMD64ListType)
    (elem : Constant S btcdAMD64ElementTypeBase btcdAMD64ElementType)
    (code : Linked G.p BtcdBestAMD64.image m)
    (locks : Linked G.p BtcdLockAMD64.image m) (index : Linked G.p BtcdIndexAMD64.image m)
    (views : Linked G.p BtcdViewAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (i + 24#64, 24), (v, 4)]
      ([(i + 56#64, 8)] ++ (ks ++ hs)) (G.deep + 104 + 96)
      (nodesCost G V K.card (a.length - c) (l.length - c)))
    (able : ∀ s ∈ ks ++ hs, Able G.base S s) (away : ∀ s ∈ ks ++ hs, Away s [(r 4, 8), (i + 56#64,
        8)])
    (home : Away (r 4, 8) [(i + 56#64, 8)]) (site : BestSite G.base S (r 0) i v) (spill : Owned
        (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (free : LockAt m (i + 24#64) 0#64 0#64 0#64) (free' : readLE m v 4 = 0#64)
    (single : ∀ s ∈ ks, ∀ s' ∈ ks, s ≠ s' → Apart s s')
    (bytes : ∀ s ∈ ks, Owned (reads G.p) (writes G.p) 1 s) (apart : ∀ s ∈ hs, Away s ks)
    (set : readLE m (i + 56#64) 8 = d) (marks : V.marks m d hs K)
    (spots : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], s ∈ ks ∧ Lasting G.base m s)
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap))
    (chain : ChainAt G.base S (r 3) a) (view : ViewIn G.base S m v p t cap l)
    (fork : ForkAt S (r 3) a t l c) (pos : 0 < c) (two : 2 ≤ a.length)
    (status : ∀ j < a.length, (back S (r 3) j + 112#64, 1) ∈ ks) :
    Leads G.p G.lib ⟨btcdAMD64BestNodesBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BestNodesBase, r, g, m, fs⟩
      ([(r 4 + 8#64, 16), (i + 24#64, 24), (v, 4)] ++ (ks ++ hs))
      (nodesCost G V K.card (a.length - c) (l.length - c)) fun q heap =>
        LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧ readLE heap v 4 = 0#64 ∧
          (((∀ j, j = 1 ∨ j < a.length - c → Clean m (back S (r 3) j)) ∧
            (∀ s ∈ ks ++ hs, Same s m heap) ∧ ∃ ds ls, NewLists G m heap (q 0) (q 3) ds ls
              (descend S t (l.length - c)) (climb S (r 3) (a.length - c))) ∨
          ∃ j, (j = 1 ∨ j < a.length - c) ∧
            NodesMarked G S V (r 3) d ks hs K m heap (q 0) (q 3) j)) := by
  have one : V.total K.card ≤ (a.length - c + 1) * V.total (K.card + (a.length - c)) :=
    (lib.mono (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have some (j : Nat) (lt : j < a.length - c) : j * V.total (K.card + (a.length - c)) ≤
      (a.length - c + 1) * V.total (K.card + (a.length - c)) := Nat.mul_le_mul_right _ (by omega)
  rw [nodesCost] at ready ⊢
  generalize (a.length - c + 1) * V.total (K.card + (a.length - c)) = w at ready one some ⊢
  have node := (chain.node (k := 0) (by omega)).choose_spec
  have shown (j : Nat) (lt : j < a.length) :
      Shown (reads G.p) 1 (back S (r 3) j + 112#64, 1) := (bytes _ (status j lt)).toShown
  refine ((leads_nodesStart rt type code ready able away home site spill free free').frozen
    G.keep).bind fun ⟨_, q, g, heap, seg⟩ both => ?_
  obtain ⟨⟨rfl, rfl, D, L, f, fr, walk, empty, same⟩, frozen⟩ := both
  change Frozen (user G.p) m heap at frozen
  dsimp only at walk empty same
  x_transport frozen
  have clean {k : Word} {h : Memory} (mem : (k + 112#64, 1) ∈ ks)
      (all : ∀ s ∈ ks ++ hs, Same s m h) : Clean h k ↔ Clean m k := by
    rw [Clean, Clean, (all _ (List.mem_append_left _ mem)).read .refl]
  have mark : Marking G S (nodesCall r i v (ks ++ hs) (w + (l.length - c) * G.fee +
      (a.length - c) * G.fee + 2 * G.fee) m) V i d hs ks hs K heap :=
    ⟨single, bytes, apart, set, lib.marks_same marks fun s mem =>
      same s (List.mem_append_right _ mem), fun s mem x hit =>
        ⟨(able s (List.mem_append_right _ mem) x hit).1,
          (able s (List.mem_append_right _ mem) x hit).2.1,
          (walk.pool.held s (List.mem_append_left _ (List.mem_append_right _ mem)) x hit).live,
          fun _ => ⟨s, mem, hit⟩⟩⟩
  refine ((leads_nodesParent code index fr walk (a := back S (r 3) 1) (List.mem_append_left _
    (status 1 two)) rfl (fun x hit => node.own x ?_) (shown_prefix node.shown (by decide)
      (by decide)) (shown 1 two)).frozen G.keep).bind fun ⟨_, q₁, g₁, heap₁, seg⟩ both => ?_
  · have part : Part (r 3, 8) (r 3, 112) := by region
    exact part x hit
  obtain ⟨⟨rfl, parent, walk₁, same₁, empty₁⟩, frozen⟩ := both
  change Frozen (user G.p) heap heap₁ at frozen
  dsimp only at parent walk₁ same₁ empty₁
  have all₁ := same_all same same₁
  have none₁ : ListAt heap₁ D [] [] := empty.same empty₁ fun _ mem => (nomatch mem)
  replace mark : Marking G S (nodesCall r i v (ks ++ hs) (w + (l.length - c) * G.fee +
      (a.length - c) * G.fee + 2 * G.fee) m) V i d hs ks hs K heap₁ :=
    { mark with
      marks := lib.marks_same mark.marks fun s mem => same₁ s (List.mem_append_right _ mem)
      fresh := fun s mem => (mark.fresh s mem).last
        (walk₁.pool.held s (List.mem_append_left _ (List.mem_append_right _ mem))) }
  x_transport frozen
  rw [clean (status 1 two) same] at parent
  rcases parent with ⟨good, rfl⟩ | ⟨bad, rfl⟩
  · have lasting (s : Word × Nat) (mem : s ∈ [(v + 8#64, 24), (p, 8 * cap)]) :
        s ∈ ks ++ hs ∧ Lasting G.base heap₁ s :=
      ⟨List.mem_append_left _ (spots s mem).1, (spots s mem).2.grown walk₁.state.now.live⟩
    have view₁ := view.same (all₁ _ (lasting _ (.head _)).1)
      (all₁ _ (lasting _ (.tail _ (.head _))).1)
    refine ((leads_nodesFork code views fr walk₁ lasting array view₁ chain).frozen
      G.keep).bind fun ⟨_, q₂, g₂, heap₂, seg⟩ both => ?_
    obtain ⟨⟨rfl, c', fork', rfl, at₅, at₁₀, walk₂, same₂, empty₂⟩, frozen⟩ := both
    obtain rfl := fork.unique fork'
    change Frozen (user G.p) heap₁ heap₂ at frozen
    dsimp only at at₅ at₁₀ walk₂ same₂ empty₂
    have all₂ := same_all all₁ same₂
    have none₂ : ListAt heap₂ D [] [] := none₁.same empty₂ fun _ mem => (nomatch mem)
    x_transport frozen
    have path := chain_above chain pos fork.le
    refine ((leads_attach (k := 0) rt elem code index fr path (fun j lt =>
      ⟨List.mem_append_left _ (status j (by omega)), shown j (by omega)⟩) _ (Nat.zero_add _) walk₂
      at₅ at₁₀ fun j lt => absurd lt (Nat.not_lt_zero j)).frozen
        G.keep).bind fun ⟨_, q₃, g₃, heap₃, seg⟩ both => ?_
    obtain ⟨⟨rfl, same₃, empty₃, all⟩, frozen⟩ := both
    change Frozen (user G.p) heap₂ heap₃ at frozen
    dsimp only at same₃ empty₃ all
    have all₃ := same_all all₂ same₃
    have none₃ : ListAt heap₃ D [] [] := none₂.same empty₃ fun _ mem => (nomatch mem)
    x_transport frozen
    rcases all with ⟨every, rfl, ys, walk₃⟩ | ⟨j, lt, bad, -, rfl, list, ys, at₅, walk₃⟩
    · have lasting₃ (s : Word × Nat) (mem : s ∈ [(v + 8#64, 24), (p, 8 * cap)]) :
          s ∈ ks ++ hs ∧ Lasting G.base heap₃ s :=
        ⟨(lasting s mem).1, (spots s mem).2.grown walk₃.state.now.live⟩
      have view₃ := view.same (all₃ _ (lasting _ (.head _)).1)
        (all₃ _ (lasting _ (.tail _ (.head _))).1)
      refine ((leads_nodesTip code views fr walk₃ none₃ lasting₃ array view₃).frozen
        G.keep).bind fun ⟨_, q₄, g₄, heap₄, seg⟩ both => ?_
      obtain ⟨⟨rfl, rfl, at₄, walk₄, list₄, same₄⟩, frozen⟩ := both
      change Frozen (user G.p) heap₃ heap₄ at frozen
      dsimp only at at₄ walk₄ list₄ same₄
      x_transport frozen
      refine ((leads_detach (k := 0) rt elem code fr (fork.above_tip view.chain pos) _
        (Nat.zero_add _) walk₄ at₄).frozen G.keep).bind fun ⟨_, q₅, g₅, heap₅, seg⟩ both => ?_
      obtain ⟨⟨rfl, rfl, same₅, second₅, zs, walk₅⟩, frozen⟩ := both
      change Frozen (user G.p) heap₄ heap₅ at frozen
      dsimp only at same₅ second₅ walk₅
      x_transport frozen
      have all₅ := same_all same₄ same₅
      refine (leads_nodesReturn code fr walk₅.state (.inl rfl)).mono fun t back =>
        back.imp fun x final ⟨first, second, eq⟩ => ?_
      subst first second eq
      refine ⟨walk₅.state.slots.free, walk₅.state.slots.free', .inl ⟨fun j either => ?_,
        same_all all₃ fun s mem => all₅ s (List.mem_append_left _ mem), zs, ys,
        new_lists fr walk₅ (list₄.same second₅ fun s mem => same₅ s (List.mem_append_right _ mem))
          (fun s mem => (walk₃.fresh s mem).last (walk₅.pool.held s
            (List.mem_append_left _ (List.mem_append_right _ mem)))) walk₃.owned⟩⟩
      rcases either with rfl | lt
      · exact good
      · exact (clean (status j (by omega)) all₂).mp (every j lt)
    · have mark₃ : Marking G S (nodesCall r i v (ks ++ hs) (w + (l.length - c) * G.fee +
          (a.length - c) * G.fee + 2 * G.fee) m) V i d hs ks hs K heap₃ :=
        { mark with
          marks := lib.marks_same marks fun s mem => all₃ s (List.mem_append_right _ mem)
          fresh := fun s mem => (mark.fresh s mem).last
            (walk₃.pool.held s (List.mem_append_left _ (List.mem_append_right _ mem))) }
      have mem (b : Word) (one : b ∈ climb S (r 3) j) : (b + 112#64, 1) ∈ ks := by
        obtain ⟨k, less, rfl⟩ := mem_climb.mp one
        exact status k (by omega)
      refine ((leads_markInvalid (e := 0) rt lib code locks index fr
        (N := K.card + (a.length - c)) (by rw [length_climb]; omega) (walk₃.cheaper (by
          rw [length_climb]; have := some j lt; omega)) mark₃ mem
          (climb_nodup chain (by omega)) at₅ list).frozen G.keep).bind
            fun ⟨_, q₄, g₄, heap₄, seg⟩ both => ?_
      obtain ⟨⟨rfl, rfl, list, empty₄, other, marked, hs', walk₄, mark₄⟩, frozen⟩ := both
      change Frozen (user G.p) heap₃ heap₄ at frozen
      dsimp only at list empty₄ other marked walk₄ mark₄
      x_transport frozen
      refine (leads_nodesReturn code fr walk₄.state (.inr (.inr ⟨rfl, list⟩))).mono fun t back =>
        back.imp fun x final ⟨first, second, eq⟩ => ?_
      subst first second eq
      refine ⟨walk₄.state.slots.free, walk₄.state.slots.free', .inr ⟨j, .inr lt,
        nodes_marked fr walk₄ mark₄ (none₃.same empty₄ fun _ mem => (nomatch mem))
          (fun yes => bad ((clean (status j (by omega)) all₂).mpr yes)) (fun b one => ?_)
          fun s mem others => same_trans (all₃ s (List.mem_append_left _ mem))
            (other s mem others)⟩⟩
      rw [marked b one, (all₃ _ (List.mem_append_left _ (mem b one))).read .refl]
  · refine ((leads_nodesMark (e := 0) lib code locks index fr
      (walk₁.cheaper (by rw [Nat.zero_add]; omega)) mark (status 0 (by omega))).frozen
        G.keep).bind fun ⟨_, q₂, g₂, heap₂, seg⟩ both => ?_
    obtain ⟨⟨rfl, rfl, empty₂, other, byte, hs', walk₂, mark₂⟩, frozen⟩ := both
    change Frozen (user G.p) heap₁ heap₂ at frozen
    dsimp only at empty₂ other byte walk₂ mark₂
    x_transport frozen
    refine (leads_nodesReturn code fr walk₂.state (.inr (.inl rfl))).mono fun t back =>
      back.imp fun x final ⟨first, second, eq⟩ => ?_
    subst first second eq
    refine ⟨walk₂.state.slots.free, walk₂.state.slots.free', .inr ⟨1, .inl rfl,
      nodes_marked fr walk₂ ?_ (none₁.same empty₂ fun _ mem => (nomatch mem)) bad
        (fun b one => ?_) fun s mem others => same_trans (all₁ s (List.mem_append_left _ mem))
          (other s mem (others _ (.head _)))⟩⟩
    · rwa [show K ∪ (climb S (r 3) 1).toFinset = insert (r 3) K from Finset.union_comm K _]
    · obtain rfl := List.mem_singleton.mp one
      exact byte.trans (congrArg (fun x => (x ||| 8#64) &&& 0xff#64)
        ((all₁ _ (List.mem_append_left _ (status 0 (by omega)))).read .refl))

end BtcLean.Impl.ISA.X86.Chain
