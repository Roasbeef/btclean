import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes

/-!
  # Go maps next to the cached ids on RV64

  btcd's checkBlockSanity asks for the ids of all transactions and puts them
  into a map. The map lies in a pool of ranges. The caches lie in other ranges.
  The theorems here are those about the map and about the caches, for a function
  that has both.

  Checked claims:
  * `leads_findBox`: `mapaccess2` keeps the caches.
  * `leads_insertBox`: `mapassign` keeps the caches.
  * `leads_idBox`: a call that asks for an id keeps the map.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {V : SetView} {sp pc t p : Word}
  {depth d k cost n g e c N : Nat} {w l new hs more ms ps rs : List (Word × Nat)}
  {m m' heap : Memory} {r : Nat → Word} {post : State → Prop} {bs : List Word} {txs : List Tx}
  {K : Finset (List (BitVec 8))} {b : List (BitVec 8)}

/-- The caches and their values are the same behind a call. -/
theorem Boxes.again (was : Boxes G S A sp l bs txs hs more m)
    (now : Now G S A sp depth (w ++ boxCells bs) (l ++ (boxCells bs ++ (hs ++ more))) new k heap)
    (same : ∀ s ∈ boxCells bs ++ (hs ++ more), Same s m heap) :
    Boxes G S A sp l bs txs hs more heap where
  pool := { was.pool with
    held := fun s mem => now.held s (List.mem_append_right _ (List.mem_append_left _ mem)) }
  held := fun s mem => now.held s (List.mem_append_right _ (List.mem_append_right _ mem))
  away := was.away
  fresh := fun s mem x hit => by
    obtain ⟨one, two, three, four⟩ := was.fresh s mem x hit
    refine ⟨one, two, ?_, four⟩
    exact (now.held s (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ mem))) x hit).live
  clear := was.clear
  apart := was.apart
  caches := caches_same was.caches (fun c mem => same c (List.mem_append_left _ mem))
    (fun _ => id) fun s mem => same s (List.mem_append_right _ mem)

/-- A call that writes only to ranges of `l` leaves them alone. -/
theorem Boxes.spared (boxes : Boxes G S A sp l bs txs hs more m) (use : Covered rs l)
    (spares : Spares (l ++ (boxCells bs ++ (hs ++ more))) rs m' heap) :
    ∀ s ∈ boxCells bs ++ (hs ++ more), Same s m' heap := fun s mem x hit =>
  spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u one other => by
    obtain ⟨v, two, part⟩ := use u one
    exact (List.mem_append.mp mem).elim
      (fun mem => boxes.pool.away s mem v two x hit (part x other))
      fun mem => boxes.away s mem v two x hit (part x other))

/-- A pool that does not meet the caches. -/
theorem Pool.beside {l' : List (Word × Nat)} (pool : Pool G S A sp l ms m)
    (cross : ∀ s ∈ ms, Away s l') : Pool G S A sp (l ++ l') ms m := { pool with
  away := fun s mem q one => (List.mem_append.mp one).elim (pool.away s mem q) (cross s mem q) }

private theorem covered_left {l' : List (Word × Nat)} (h : Covered rs w) : Covered rs (w ++ l') :=
  fun r mem => by
    obtain ⟨q, one, part⟩ := h r mem
    exact ⟨q, List.mem_append_left _ one, part⟩

private theorem spares_left {l' : List (Word × Nat)} (h : Spares (l ++ l') rs m m') :
    Spares l rs m m' := fun r mem => h r (List.mem_append_left _ mem)

/-- `mapaccess2` looks for a key and keeps the caches. -/
theorem leads_findBox (lib : SetLibrary G V) (now : Now G S A sp depth w l new k m)
    (boxes : Boxes G S A sp l bs txs hs more m) (pool : Pool G S A sp l ms m)
    (cross : ∀ s ∈ ms, Away s (boxCells bs ++ (hs ++ more))) (inside : Covered w l)
    (type : (r 10, n, g) ∈ setTypes)
    (map : V.holds (r 10) m' (r 11) (ps ++ ms) K c) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (own : Covered ps l) (key : Held G sp m (r 12, n))
    (bytes : keyAt m' (r 12) n = b) (shown : Shown G.p.readable 1 (r 12, n))
    (far : Away (sp + 8#64, 24) ((r 12, n) :: ps))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Boxes G S A sp l bs txs hs more heap ∧ (∀ s ∈ boxCells bs ++ (hs ++ more), Same s m' heap) ∧
        Pool G S A sp l ms heap ∧ V.holds (r 10) heap (r 11) (ps ++ ms) K c ∧
          q 11 = (if b ∈ K then 1#64 else 0#64) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d648#64, r, m'⟩ post := by
  refine leads_find lib (now.with_boxes boxes) (pool.beside cross) type map
    (stores.mono fun _ => List.mem_append_left _) link top thread deep (covered_left sub)
    (covered_left use) (covered_left own) key bytes shown far
    fun q heap top thread was now still spares ⟨pool', map, found⟩ frozen => ?_
  have boxes := boxes.stores (Now.able now |> fun h r mem => h r (List.mem_append_left _ mem))
    inside stores
  have same := boxes.spared use spares
  exact next q heap top thread was.drop_boxes now.drop_boxes still (spares_left spares)
    ⟨boxes.again now same, same,
      { pool' with away := fun s mem q one => pool'.away s mem q (List.mem_append_left _ one) },
      map, found⟩ frozen

/-- `mapassign` adds a key and keeps the caches. -/
theorem leads_insertBox (lib : SetLibrary G V)
    (now : Now G S A sp depth w l new (e + (V.total N - c)) m)
    (boxes : Boxes G S A sp l bs txs hs more m) (pool : Pool G S A sp l ms m)
    (cross : ∀ s ∈ ms, Away s (boxCells bs ++ (hs ++ more))) (inside : Covered w l)
    (type : (r 10, n, g) ∈ setTypes)
    (map : V.holds (r 10) m' (r 11) (ps ++ ms) K c) (few : K.card < N) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered ((sp + 8#64, 24) :: ps) w)
    (use : Covered ((sp + 8#64, 24) :: ps) l) (key : Held G sp m (r 12, n))
    (bytes : keyAt m' (r 12) n = b) (shown : Shown G.p.readable 1 (r 12, n))
    (far : Away (sp + 8#64, 24) ((r 12, n) :: ps)) (near : Away (r 12, n) ps)
    (nearer : Away (r 12, n) ms)
    (next : ∀ ms' c' q heap, q 2 = sp → q 27 = G.thread →
      Now G S A sp depth w l new (e + (V.total N - c)) m' →
      Now G S A sp depth w l new (e + (V.total N - c')) heap → Still S.I S.start heap →
      Spares l ((sp + 8#64, 24) :: ps) m' heap →
      Boxes G S A sp l bs txs hs more heap ∧ Pool G S A sp l ms' heap ∧
        (∀ s ∈ ms', Away s (boxCells bs ++ (hs ++ more))) ∧
          V.holds (r 10) heap (r 11) (ps ++ ms') (insert b K) c' ∧
            Shown G.p.readable 1 (q 10, 1) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d8c8#64, r, m'⟩ post := by
  refine leads_insert lib (now.with_boxes boxes) (pool.beside cross) type map few
    (stores.mono fun _ => List.mem_append_left _) link top thread deep (covered_left sub)
    (covered_left use) key bytes shown far near nearer
    fun ms' c' q heap top thread was now still spares ⟨pool', map, elem⟩ frozen => ?_
  have boxes := boxes.stores (Now.able now |> fun h r mem => h r (List.mem_append_left _ mem))
    inside stores
  exact next ms' c' q heap top thread was.drop_boxes now.drop_boxes still (spares_left spares)
    ⟨boxes.again now (boxes.spared use spares),
      { pool' with away := fun s mem q one => pool'.away s mem q (List.mem_append_left _ one) },
      fun s mem q one => pool'.away s mem q (List.mem_append_right _ one), map,
      elem⟩ frozen

/-- A call that asks the structure at `b` for a hash and keeps the map. -/
theorem leads_idBox {b : Word} {tx : Tx} {i : Nat} {h : Hash256}
    (now : Now G S A sp depth w l new k m) (boxes : Boxes G S A sp l bs txs hs more m)
    (pool : Pool G S A sp l ms m) (cross : ∀ s ∈ ms, Away s (boxCells bs ++ (hs ++ more)))
    (one : bs[i]? = some b) (two : txs[i]? = some tx)
    (call : Ready G S r m' [(sp + 8#64, 8), (b + 8#64, 24)] (hs ++ more) d cost →
      Caches G m' (hs ++ more) b tx →
      Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ [(sp + 8#64, 8), (b + 8#64, 24)] cost
        fun q heap => ∃ new, IdResult G m' (hs ++ more) b tx h new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : d ≤ depth) (sub : Covered [(sp + 8#64, 8)] w)
    (use : Covered [(sp + 8#64, 8)] l) (cheap : cost ≤ k)
    (next : ∀ new' q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8)] m' heap →
      Boxes G S A sp l bs txs hs (more ++ new') heap ∧ Pool G S A sp l ms heap ∧
        (∀ s ∈ ms, Same s m' heap) ∧
          (∀ s ∈ ms, Away s (boxCells bs ++ (hs ++ (more ++ new')))) ∧
            BoxId G (hs ++ more) h new' q heap →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  have all : Boxes G S A sp (l ++ ms) bs txs hs more m := { boxes with
    pool := { boxes.pool with
      away := fun s mem q one => (List.mem_append.mp one).elim (boxes.pool.away s mem q)
        fun one => (cross q one s (List.mem_append_left _ mem)).symm }
    away := fun s mem q one => (List.mem_append.mp one).elim (boxes.away s mem q)
      fun one => (cross q one s (List.mem_append_right _ mem)).symm }
  refine leads_boxId (now.with_pool pool) all one two call
    (stores.mono fun _ => List.mem_append_left _) (fun s mem => ?_) link top thread deep
    (covered_left sub) (covered_left use) cheap
    fun new' q heap top thread was now still spares ⟨boxes', id⟩ frozen => ?_
  · refine (List.mem_append.mp mem).elim (fun mem => covered_left inside s mem) fun mem =>
      ⟨s, List.mem_append_right _ mem, .refl⟩
  · refine next new' q heap top thread was.drop_pool now.drop_pool still (spares_left spares)
      ⟨boxes'.less fun s mem => ⟨s, List.mem_append_left _ mem, .refl⟩, now.pool pool.away,
        fun s mem x hit => ?_, fun s mem q one => ?_, id⟩ frozen
    · refine spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u one other => ?_)
      obtain ⟨v, two, part⟩ := use u one
      exact pool.away s mem v two x hit (part x other)
    · exact ((List.mem_append.mp one).elim (fun one => boxes'.pool.away q one s)
        (fun one => boxes'.away q one s) (List.mem_append_right _ mem)).symm

end BtcLean.Impl.ISA.RV64.Go
