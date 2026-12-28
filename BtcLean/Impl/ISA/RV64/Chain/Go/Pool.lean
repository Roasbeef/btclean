import BtcLean.Impl.ISA.RV64.Chain.Go.Call
import BtcLean.Impl.ISA.RV64.Chain.Go.SetLibrary

/-!
  # Sets during the run of a Go function

  A set can own any number of tables on the heap. The predicate `Pool` says
  that the function owns these ranges. They stay out of the lists of `Now`,
  because the tactics need lists of known length.

  Checked claims:
  * `leads_pool`: a call that does not know the pool keeps it.
  * `leads_find` and `leads_insert`: the calls for a set.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function `A` owns the ranges `hs`. They meet no range of `l`. -/
structure Pool (G : Program) (S : Given) (A : Activation) (sp : Word)
    (l hs : List (Word × Nat)) (m : Memory) : Prop where
  /-- The function may write them. -/
  able : ∀ r ∈ hs, Able G S r
  /-- Calls leave them alone. -/
  held : ∀ r ∈ hs, Held G sp m r
  /-- The caller does not rely on them. -/
  mine : ∀ r ∈ hs, ∀ x, Hits r x → G.heap.Safe A.base A.mem x → ¬Outside A.writes x
  /-- They meet no other range. -/
  away : ∀ r ∈ hs, Away r l

variable {G : Program} {S : Given} {A : Activation} {V : SetView} {sp pc t p : Word}
  {depth k cost n g e c N : Nat} {w l l' new hs ps rs : List (Word × Nat)} {m m' : Memory}
  {r : Nat → Word} {post : State → Prop} {out : (Nat → Word) → Memory → Prop}
  {K : Finset (List (BitVec 8))} {b : List (BitVec 8)}

/-- At first there are no such ranges. -/
theorem Pool.nil : Pool G S A sp l [] m := by constructor <;> intro _ mem <;> cases mem

/-- Writes to other ranges keep the pool. -/
theorem Pool.stores (h : Pool G S A sp l hs m) (able : ∀ r ∈ w, Able G S r)
    (stores : Changes w m m') : Pool G S A sp l hs m' where
  able := h.able
  held r mem := (h.held r mem).grown fun x => by rw [live_same able stores]; exact id
  mine := h.mine
  away := h.away

/-- They keep its bytes. -/
theorem Pool.same (h : Pool G S A sp l hs m) (sub : Covered w l) (stores : Changes w m m') :
    ∀ s ∈ hs, Same s m m' := fun s mem x hit =>
  stores x (outside_iff.mpr fun q one other => by
    obtain ⟨u, two, part⟩ := sub q one
    exact h.away s mem u two x hit (part x other))

/-- Writes outside the set and the pool keep the set. -/
theorem Pool.map (h : Pool G S A sp l hs m) (lib : SetLibrary G V)
    (map : V.holds t m p (ps ++ hs) K c) (sub : Covered w l) (stores : Changes w m m')
    (far : ∀ q ∈ w, Away q ps) : V.holds t m' p (ps ++ hs) K c := by
  refine lib.same map fun s mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact fun x hit => stores x (outside_iff.mpr fun q one other => far q one s mem x other hit)
  · exact h.same sub stores s mem

/-- The pool joins the lists of `Now`. -/
theorem Now.with_pool (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l' hs m) :
    Now G S A sp depth (w ++ hs) (l ++ hs) new k m := { now with
  able := fun r mem => (List.mem_append.mp mem).elim (now.able r) (pool.able r)
  held := fun r mem => (List.mem_append.mp mem).elim (now.held r) (pool.held r)
  mine := fun r mem => (List.mem_append.mp mem).elim (now.mine r) (pool.mine r) }

/-- It leaves them again. -/
theorem Now.drop_pool (now : Now G S A sp depth (w ++ hs) (l ++ hs) new k m) :
    Now G S A sp depth w l new k m := { now with
  able := fun r mem => now.able r (List.mem_append_left _ mem)
  held := fun r mem => now.held r (List.mem_append_left _ mem)
  mine := fun r mem => now.mine r (List.mem_append_left _ mem) }

/-- The pool behind a call. -/
theorem Now.pool (now : Now G S A sp depth (w ++ hs) (l ++ hs) new k m)
    (away : ∀ r ∈ hs, Away r l) : Pool G S A sp l hs m where
  able := fun r mem => now.able r (List.mem_append_right _ mem)
  held := fun r mem => now.held r (List.mem_append_right _ mem)
  mine := fun r mem => now.mine r (List.mem_append_right _ mem)
  away := away

/-- The spill area of a call meets no range of a set. -/
theorem Pool.spill {s t : Word × Nat} (h : Pool G S A sp l hs m) (use : Covered [s] l)
    (far : Away s (t :: ps)) : Away s (t :: (ps ++ hs)) := by
  intro q mem
  rw [← List.cons_append] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact far q mem
  · obtain ⟨u, one, part⟩ := use s (.head _)
    exact fun x hit other => h.away q mem u one x other (part x hit)

/-- An input meets no range that the function writes. -/
theorem Pool.away_input {s : Word × Nat} (h : Pool G S A sp l hs m) (own : Within S.I s) :
    Away s hs := fun q mem x hit other => (h.able q mem x other).2.2 (own x hit)

private theorem spares_left (h : Spares (l ++ hs) rs m m') : Spares l rs m m' :=
  fun r mem => h r (List.mem_append_left _ mem)

private theorem covered_left (h : Covered rs w) : Covered rs (w ++ hs) := fun r mem => by
  obtain ⟨q, one, part⟩ := h r mem
  exact ⟨q, List.mem_append_left _ one, part⟩

private theorem changes_left (h : Changes w m m') : Changes (w ++ hs) m m' :=
  h.mono fun _ => List.mem_append_left _

/-- A call that does not know the pool keeps its bytes. -/
theorem leads_pool (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (call : Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ rs cost out))
    (stores : Changes w m m') (top : r 2 = sp) (thread : r 27 = G.thread)
    (sub : Covered rs w) (use : Covered rs l) (cheap : cost ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap → Spares l rs m' heap →
      Pool G S A sp l hs heap ∧ (∀ s ∈ hs, Same s m' heap) ∧ out q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  refine leads_go (now.with_pool pool) call (changes_left stores) top thread (covered_left sub)
    cheap fun q heap top thread was now still spares out frozen => ?_
  refine next q heap top thread was.drop_pool now.drop_pool still (spares_left spares)
    ⟨now.pool pool.away, fun s mem x hit => ?_, out⟩ frozen
  refine spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u one other => ?_)
  obtain ⟨v, two, part⟩ := use u one
  exact pool.away s mem v two x hit (part x other)

/-- `mapaccess2` looks for a key. The set lies in the known ranges `ps` and in
the pool. The key is an input or lies in a known range. Its bytes are `b`. -/
theorem leads_find (lib : SetLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l hs m) (type : (r 10, n, g) ∈ setTypes)
    (map : V.holds (r 10) m' (r 11) (ps ++ hs) K c) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (own : Covered ps l) (key : Held G sp m (r 12, n))
    (bytes : keyAt m' (r 12) n = b) (shown : Shown G.p.readable 1 (r 12, n))
    (far : Away (sp + 8#64, 24) ((r 12, n) :: ps))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l hs heap ∧ V.holds (r 10) heap (r 11) (ps ++ hs) K c ∧
        q 11 = (if b ∈ K then 1#64 else 0#64) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d648#64, r, m'⟩ post := by
  subst top bytes
  have big := (now.with_pool pool).hold key
  have ready : Ready G S r m' [(r 2 + 8#64, 24)] ((r 12, n) :: (ps ++ hs)) G.deep 0 := by
    refine big.ready (changes_left stores) link rfl thread (covered_left sub) ?_ ?_ deep
      (Nat.zero_le _) ⟨?_, trivial⟩
    · intro s mem
      obtain ⟨q, one, part⟩ := use s mem
      exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ one), part⟩
    · intro s mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_cons_self, .refl⟩
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨q, one, part⟩ := own s mem
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ one), part⟩
      · exact ⟨s, List.mem_cons_of_mem _ (List.mem_append_right _ mem), .refl⟩
    · exact pool.spill use far
  refine leads_pool now pool (lib.find S r m' n g _ K c type map ready shown) stores rfl thread sub
    use (Nat.zero_le _) fun q heap top thread was now still spares out frozen => ?_
  obtain ⟨pool, same, found⟩ := out
  refine next q heap top thread was now still spares ⟨pool, lib.same map ?_, found⟩ frozen
  intro s mem
  rcases List.mem_append.mp mem with mem | mem
  · intro x hit
    obtain ⟨u, one, part⟩ := own s mem
    refine spares u one x (part x hit) (outside_iff.mpr fun v two other => ?_)
    obtain rfl := List.mem_singleton.mp two
    exact far s (.tail _ mem) x other hit
  · exact same s mem

/-- `mapassign` adds a key. The set may get new ranges, which join the pool. -/
theorem leads_insert (lib : SetLibrary G V)
    (now : Now G S A sp depth w l new (e + (V.total N - c)) m)
    (pool : Pool G S A sp l hs m) (type : (r 10, n, g) ∈ setTypes)
    (map : V.holds (r 10) m' (r 11) (ps ++ hs) K c) (few : K.card < N) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered ((sp + 8#64, 24) :: ps) w)
    (use : Covered ((sp + 8#64, 24) :: ps) l) (key : Held G sp m (r 12, n))
    (bytes : keyAt m' (r 12) n = b) (shown : Shown G.p.readable 1 (r 12, n))
    (far : Away (sp + 8#64, 24) ((r 12, n) :: ps)) (near : Away (r 12, n) ps)
    (nearer : Away (r 12, n) hs)
    (next : ∀ hs' c' q heap, q 2 = sp → q 27 = G.thread →
      Now G S A sp depth w l new (e + (V.total N - c)) m' →
      Now G S A sp depth w l new (e + (V.total N - c')) heap → Still S.I S.start heap →
      Spares l ((sp + 8#64, 24) :: ps) m' heap →
      Pool G S A sp l hs' heap ∧
        V.holds (r 10) heap (r 11) (ps ++ hs') (insert b K) c' ∧
        Shown G.p.readable 1 (q 10, 1) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d8c8#64, r, m'⟩ post := by
  subst top bytes
  have both := now.with_pool pool
  have big := both.hold key
  have most : V.total (K.card + 1) ≤ V.total N := lib.mono few
  have wide : ∀ {v : List (Word × Nat)}, Covered ((r 2 + 8#64, 24) :: ps) v →
      Covered ((r 2 + 8#64, 24) :: (ps ++ hs)) (v ++ hs) := fun h s mem => by
    rw [← List.cons_append] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact covered_left h s mem
    · exact ⟨s, List.mem_append_right _ mem, .refl⟩
  have ready : Ready G S r m' [(r 2 + 8#64, 24)] ((r 12, n) :: (ps ++ hs)) G.deep
      (V.total (K.card + 1) - c) := by
    refine big.ready (changes_left stores) link rfl thread
      (fun s one => wide sub s (List.mem_singleton.mp one ▸ .head _)) (fun s one => ?_)
      (fun s mem => ?_) deep (by omega) ⟨pool.spill ?_ far, trivial⟩
    · obtain ⟨q, one, part⟩ := wide use s (List.mem_singleton.mp one ▸ .head _)
      exact ⟨q, List.mem_cons_of_mem _ one, part⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_cons_self, .refl⟩
      · obtain ⟨q, one, part⟩ := wide use s (.tail _ mem)
        exact ⟨q, List.mem_cons_of_mem _ one, part⟩
    · exact fun s one => use s (List.mem_singleton.mp one ▸ .head _)
  have able s (mem : s ∈ ps ++ hs) : Able G S s := by
    obtain ⟨q, one, part⟩ := wide sub s (.tail _ mem)
    exact (both.able q one).part part
  refine leads_go both (lib.insert S r m' n g _ K c type map ready able
    (fun s mem => (List.mem_append.mp mem).elim (near s) (nearer s)) shown) (changes_left stores)
    rfl thread (wide sub) (by omega) fun q heap top thread was now still spares out frozen => ?_
  obtain ⟨more, c', map, le, room, fresh, elem⟩ := out
  have top := (lib.bound map).trans (lib.mono (Finset.card_insert_le _ _))
  have after : Now G S A (r 2) depth w l new (e + (V.total N - c')) heap := { now.drop_pool with
    room := by have := was.room; omega }
  have was := was.drop_pool
  have grown s (mem : s ∈ more) := Now.grow (r := s) was now.drop_pool (fresh s mem)
    fun _ mem => by cases mem
  refine next (hs ++ more) c' q heap ‹_› thread was after still
    (fun s mem x hit off => ?_) ⟨⟨?_, ?_, ?_, ?_⟩, by rwa [List.append_assoc] at map, elem⟩ frozen
  · refine spares s (List.mem_append_left _ mem) x hit (outside_iff.mpr fun u one other => ?_)
    rw [← List.cons_append] at one
    rcases List.mem_append.mp one with one | one
    · exact outside_iff.mp off u one other
    · exact pool.away u one s mem x other hit
  · exact fun s mem => (List.mem_append.mp mem).elim (pool.able s)
      fun mem => (grown s mem).able s List.mem_cons_self
  · exact fun s mem => (List.mem_append.mp mem).elim
      (fun mem => now.held s (List.mem_append_right _ mem))
      fun mem => (grown s mem).held s List.mem_cons_self
  · exact fun s mem => (List.mem_append.mp mem).elim (pool.mine s)
      fun mem => (grown s mem).mine s List.mem_cons_self
  · exact fun s mem => (List.mem_append.mp mem).elim (pool.away s)
      fun mem => was.away (fresh s mem) (fun q one => ⟨q, one, .refl⟩) fun _ mem => by cases mem

end BtcLean.Impl.ISA.RV64.Go
