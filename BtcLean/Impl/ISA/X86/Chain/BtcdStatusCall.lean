import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.X86.Chain.BtcdSetStatus
import BtcLean.Impl.ISA.X86.Chain.Go.Fewer
import BtcLean.Impl.ISA.X86.Chain.Go.Narrow

/-!
  # Calls that read and change the status of a block on x86-64

  A function that connects blocks owns the status bytes of some nodes. They lie
  in a `Pool`. The storage of the set of changed nodes is another pool.

  Checked claims:
  * `leads_readStatus`: the call of `NodeStatus`.
  * `leads_writeStatus`: the call of `SetStatusFlags`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Fresh Given IndexView Now Pool covered_front)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {r : Nat → Word}
  {m m' : Memory} {sp d : Word} {depth k : Nat} {w l new hs ks : List (Word × Nat)}
  {K : Finset Word} {post : State → Prop}

private theorem covered_trans {u v : List (Word × Nat)} (h : Covered u v) (h' : Covered v w) :
    Covered u w := fun s mem => by
  obtain ⟨q, one, part⟩ := h s mem
  obtain ⟨t, two, part'⟩ := h' q one
  exact ⟨t, two, part.trans part'⟩

private theorem covered_append {u v ws : List (Word × Nat)} (h : Covered u v) :
    Covered (u ++ ws) (v ++ ws) := fun s mem => by
  rcases List.mem_append.mp mem with mem | mem
  · exact covered_front h s mem
  · exact ⟨s, List.mem_append_right _ mem, .refl⟩

/-- `NodeStatus` reads a byte of the pool. -/
theorem leads_readStatus (now : Now G.base S A sp depth w l new k m)
  (pool : Pool G.base S A sp l hs m)
    (code : Linked G.p BtcdIndexAMD64.image m') (mem : (r 3 + 112#64, 1) ∈ hs)
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0 + 40#64, 4))
    (free : readLE m' (r 0 + 40#64) 4 = 0#64)
    (shown : Shown (reads G.p) 1 (r 3 + 112#64, 1)) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (off : Away (sp, 8) [(sp + 8#64, 16), (r 0 + 40#64, 4)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread)
    (deep : G.deep + 48 ≤ depth) (sub : Covered [(sp + 8#64, 16), (r 0 + 40#64, 4)] w)
    (inner : Covered w l) (far : Apart (sp + 8#64, 16) (r 0 + 40#64, 4))
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 16), (r 0 + 40#64, 4)] m' heap →
      Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ q 0 = readLE m (r 3 + 112#64) 1 ∧
        readLE heap (r 0 + 40#64) 4 = 0#64 →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64IndexStatusBase, r, g, m', fs⟩ post := by
  subst top
  have use := covered_trans sub inner
  have ready := (ready_pool
    (qs := []) now pool stores link high off forward low_zero high_zero rfl thread sub use
    (fun _ mem => (nomatch mem)) deep (Nat.zero_le k)
    ⟨List.forall_mem_singleton.mpr far, fun _ mem => (nomatch mem), trivial⟩).smaller
    (l' := [(r 3 + 112#64, 1)]) fun s one => ⟨s, List.mem_singleton.mp one ▸ mem, .refl⟩
  refine leads_keep now pool
    (leads_statusNow code ready lock free shown) stores rfl sub use inner (Nat.zero_le k)
      fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨pool', bytes, value, free⟩ := out
  exact next q g' heap top same forward was after still spares
    ⟨pool', bytes, value.trans ((pool.same inner stores _ mem).read .refl), free⟩ frozen

/-- `SetStatusFlags` changes a byte of the pool `ks` and renews the pool `hs` with
the set of changed nodes. -/
theorem leads_writeStatus (lib : IndexLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (other : Pool G.base S A sp l ks m)
      (apart : ∀ s ∈ hs, Away s ks)
    (locks : Linked G.p BtcdLockAMD64.image m')
    (code : Linked G.p BtcdIndexAMD64.image m') (mem : (r 3 + 112#64, 1) ∈ ks)
    (single : ∀ t ∈ ks, t ≠ (r 3 + 112#64, 1) → Apart t (r 3 + 112#64, 1))
    (set : readLE m' (r 0 + 56#64) 8 = d) (marks : V.marks m d hs K)
    (free : LockAt m' (r 0 + 24#64) 0#64 0#64 0#64)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 24))
    (lock : Owned (reads G.p) (writes G.p) 8 (r 0 + 24#64, 24))
    (obj : Shown (reads G.p) 8 (r 0, 64))
    (byte : Owned (reads G.p) (writes G.p) 1 (r 3 + 112#64, 1)) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (off : Away (sp, 8) [(sp + 8#64, 24), (r 0 + 24#64, 24)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread)
    (deep : G.deep + 56 + 48 ≤ depth) (sub : Covered [(sp + 8#64, 24), (r 0 + 24#64, 24)] w)
    (inner : Covered w l) (place : Covered [(r 0 + 56#64, 8)] l) (own' : Covered [(sp, 8)] l)
    (far : Away (sp + 8#64, 24) [(r 0 + 24#64, 24), (r 0 + 56#64, 8)])
    (cheap : V.total K.card ≤ k)
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - V.total K.card) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (r 0 + 24#64, 24)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, s ≠ (r 3 + 112#64, 1) → Same s m heap) ∧
        readLE heap (r 3 + 112#64) 1 = (readLE m (r 3 + 112#64) 1 ||| r 1) &&& 0xff#64 ∧
        LockAt heap (r 0 + 24#64) 0#64 0#64 0#64 ∧
        (∃ hs', (Pool G.base S A sp l hs' heap ∧ (∀ s ∈ hs', Away s ks) ∧
          ∀ s ∈ hs', Fresh G.base A.mem heap hs s) ∧ V.marks heap d hs' (insert (r 3) K)) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64IndexSetStatusBase, r, g, m', fs⟩ post := by
  subst top
  have one : Pool G.base S A (r 4) l [(r 3 + 112#64, 1)] m := other.sub (by simpa using mem)
  have rest : Pool G.base S A (r 4) (l ++ [(r 3 + 112#64, 1)])
      (ks.filter (· ≠ (r 3 + 112#64, 1))) m :=
    (other.sub fun s mem => (List.mem_filter.mp mem).1).more fun t mem => away_cons
      (single t (List.mem_filter.mp mem).1 (of_decide_eq_true (List.mem_filter.mp mem).2)) away_nil
  have pool' : Pool G.base S A (r 4) (l ++ [(r 3 + 112#64, 1)]) hs m :=
    pool.more fun t mem' => away_cons (apart t mem' _ mem) away_nil
  have near {s : Word × Nat} {v : List (Word × Nat)} (sub : Covered v l) (mem' : s ∈ v) :
      Apart (r 3 + 112#64, 1) s := by
    obtain ⟨q, two, part⟩ := sub s mem'
    exact (one.away _ (.head _) q two).mono_right part
  have use := covered_trans sub inner
  have wide : Covered [(r 4, 8), (r 0 + 56#64, 8)] l := fun s mem' =>
    (List.mem_cons.mp mem').elim (fun eq => own' s (by simp [eq])) (place s)
  have clear : Away (r 4, 8) [(r 4 + 8#64, 24), (r 0 + 24#64, 24), (r 3 + 112#64, 1)] :=
    away_cons (off _ (.head _)) (away_cons (off _ (.tail _ (.head _)))
      (away_cons (near own' (.head _)).symm away_nil))
  have ready := ready_pool (rs := [(r 4 + 8#64, 24), (r 0 + 24#64, 24),
    (r 3 + 112#64, 1)]) (qs := [(r 0 + 56#64, 8)]) (d := G.deep + 56 + 48)
    (cost := V.total K.card) (now.with_pool one) pool'
      (stores.mono fun _ => List.mem_append_left _) link high clear forward low_zero high_zero rfl
          thread
    (covered_append sub) (covered_append use) (covered_front place) deep cheap
    ⟨List.forall_mem_cons.mpr ⟨far _ (.head _), List.forall_mem_cons.mpr
      ⟨(near use (.head _)).symm, List.forall_mem_singleton.mpr (far _ (.tail _ (.head _)))⟩⟩,
      List.forall_mem_cons.mpr ⟨(near use (.tail _ (.head _))).symm,
        List.forall_mem_singleton.mpr (by region)⟩,
      List.forall_mem_singleton.mpr (near place (.head _)), trivial⟩
  have call := leads_indexSetStatus (f := g) (fs := fs) lib locks code ready pool.able (fun s mem' t
      two => by
    obtain ⟨q, three, part⟩ := wide t two
    exact (pool.away s mem' q three).mono_right part) spill obj lock free set
    (lib.marks_same marks (pool.same inner stores)) byte
  refine leads_renew (now.with_pool one) pool' rest
    (fun s mem' t two => apart s mem' t (List.mem_filter.mp two).1) call
    (stores.mono fun _ => List.mem_append_left _) rfl (covered_append sub)
    (covered_append use) (covered_append inner) cheap
    fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, rest', bytes, free, value, hs', marks, fresh⟩ := out
  obtain ⟨own, near', fresh⟩ := renew hs' fresh
  have front : Covered l (l ++ [(r 3 + 112#64, 1)]) := covered_front fun s mem => ⟨s, mem, .refl⟩
  have byte' := after.pool (one.away)
  have part (s : Word × Nat) (mem' : s ∈ ks) : ∃ v, Pool G.base S A (r 4) l v heap ∧ s ∈ v := by
    by_cases eq : s = (r 3 + 112#64, 1)
    · exact ⟨_, byte', List.mem_singleton.mpr eq⟩
    · exact ⟨_, rest'.less front, List.mem_filter.mpr ⟨mem', decide_eq_true eq⟩⟩
  refine next q g' heap top same forward was.drop_pool after.drop_pool still
    (fun s mem' x hit off => ?_)
    ⟨⟨?_, ?_, ?_, ?_⟩, fun s mem' ne => bytes s (List.mem_filter.mpr ⟨mem', decide_eq_true ne⟩),
      ?_, free, hs', ⟨own.less front, fun s mem' t two => ?_, fresh⟩, marks⟩ frozen
  · refine spares s (List.mem_append_left _ mem') x hit (outside_iff.mpr fun t two other => ?_)
    rcases List.mem_append.mp (show t ∈ [(r 4 + 8#64, 24), (r 0 + 24#64, 24)] ++
      [(r 3 + 112#64, 1)] from two) with two | two
    · exact outside_iff.mp off t two other
    · exact one.away t two s mem' x other hit
  · exact fun s mem' => by obtain ⟨v, own, at_⟩ := part s mem'; exact own.able s at_
  · exact fun s mem' => by obtain ⟨v, own, at_⟩ := part s mem'; exact own.held s at_
  · exact fun s mem' => by obtain ⟨v, own, at_⟩ := part s mem'; exact own.mine s at_
  · exact fun s mem' => by obtain ⟨v, own, at_⟩ := part s mem'; exact own.away s at_
  · rw [value, (other.same inner stores _ mem).read .refl]
  · by_cases eq : t = (r 3 + 112#64, 1)
    · exact own.away s mem' t (List.mem_append_right _ (List.mem_singleton.mpr eq))
    · exact near' s mem' t (List.mem_filter.mpr ⟨two, decide_eq_true eq⟩)

end BtcLean.Impl.ISA.X86.Chain
