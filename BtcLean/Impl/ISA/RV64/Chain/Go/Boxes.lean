import BtcLean.Impl.ISA.RV64.Chain.Go.IdResult
import BtcLean.Impl.ISA.RV64.Chain.Go.Narrow
import BtcLean.Impl.ISA.RV64.Chain.Go.Pool

/-!
  # The cached hashes of all transactions of a block in btcd

  A block has any number of btcutil.Tx structures. A function that asks for ids
  fills their caches. The predicate `Boxes` says that the function may do so. The
  caches stay out of the lists of `Now`, because the tactics need lists of known
  length.

  Checked claims:
  * `leads_boxes`: a call that does not know the caches keeps them.
  * `leads_boxCall`: a call that may fill all caches.
  * `leads_boxId`: a call that asks one structure for a hash.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The ranges of the pointers to the cached values. -/
def boxCells (bs : List Word) : List (Word × Nat) := bs.map fun b => (b + 8#64, 24)

/-- The function `A` may fill the caches of the structures at `bs`. The cached values
of the caller are in the ranges `hs`, and the function has made the ranges `more`.
All of this meets no range of `l`. -/
structure Boxes (G : Program) (S : Given) (A : Activation) (sp : Word) (l : List (Word × Nat))
    (bs : List Word) (txs : List Tx) (hs more : List (Word × Nat)) (m : Memory) : Prop where
  /-- The pointers. -/
  pool : Pool G S A sp l (boxCells bs) m
  /-- Calls leave the values alone. -/
  held : ∀ s ∈ hs ++ more, Held G sp m s
  /-- The values meet no other range. -/
  away : ∀ s ∈ hs ++ more, Away s l
  /-- The new ranges are new for the caller. -/
  fresh : ∀ s ∈ more, Fresh G A.mem m [] s
  /-- The values do not meet the pointers. -/
  clear : ∀ c ∈ boxCells bs, Away c (hs ++ more)
  /-- The structures do not overlap. -/
  apart : (boxCells bs).Pairwise Apart
  /-- The caches are right. -/
  caches : List.Forall₂ (Caches G m (hs ++ more)) bs txs

variable {G : Program} {S : Given} {A : Activation} {sp pc : Word}
  {depth d k cost : Nat} {w l l' new hs more rs ws : List (Word × Nat)} {m m' : Memory}
  {r : Nat → Word} {post : State → Prop} {out : (Nat → Word) → Memory → Prop} {bs : List Word}
  {txs : List Tx}

/-- Writes to other ranges keep all caches. -/
theorem caches_same {hs' : List (Word × Nat)} (h : List.Forall₂ (Caches G m hs) bs txs)
    (cells : ∀ c ∈ boxCells bs, Same c m m') (more : hs ⊆ hs') (kept : ∀ s ∈ hs, Same s m m') :
    List.Forall₂ (Caches G m' hs') bs txs := by
  induction h with
  | nil => exact .nil
  | cons one _ ih =>
    rw [boxCells, List.map_cons] at cells
    exact .cons (one.same (cells _ (.head _)) more kept) (ih fun c mem => cells c (.tail _ mem))

/-- Fewer other ranges. -/
theorem Boxes.less (h : Boxes G S A sp l bs txs hs more m) (sub : Covered l' l) :
    Boxes G S A sp l' bs txs hs more m := by
  have thin {s : Word × Nat} (far : Away s l) : Away s l' := fun t mem => by
    obtain ⟨q, one, part⟩ := sub t mem
    exact ((far q one).symm.mono part).symm
  exact { h with
    pool := { h.pool with away := fun s mem => thin (h.pool.away s mem) }
    away := fun s mem => thin (h.away s mem) }

/-- A new range meets neither the caches nor the values. The memory `m` is the one
before the call that has created it. -/
theorem Boxes.grow {t : Word × Nat} (was : Boxes G S A sp l bs txs hs more m)
    (h : Boxes G S A sp l bs txs hs more m') (fresh : Fresh G m m' [] t) :
    Boxes G S A sp (t :: l) bs txs hs more m' := by
  have clear {s : Word × Nat} (held : Held G sp m s) : Apart s t := fun x one two => by
    obtain ⟨_, bad, _⟩ := (fresh x two).2.2.2 (held x one).live
    cases bad
  exact { h with
    pool := { h.pool with
      away := fun s mem => List.forall_mem_cons.mpr ⟨clear (was.pool.held s mem),
        h.pool.away s mem⟩ }
    away := fun s mem => List.forall_mem_cons.mpr ⟨clear (was.held s mem), h.away s mem⟩ }

/-- Writes to other ranges keep the caches. -/
theorem Boxes.stores (h : Boxes G S A sp l bs txs hs more m) (able : ∀ r ∈ w, Able G S r)
    (sub : Covered w l) (stores : Changes w m m') : Boxes G S A sp l bs txs hs more m' := by
  have live : G.heap.live m' = G.heap.live m := live_same able stores
  refine { h with
    pool := h.pool.stores able stores
    held := fun s mem => (h.held s mem).grown fun x => by rw [live]; exact id
    fresh := fun s mem x hit => ?_
    caches := caches_same h.caches (h.pool.same sub stores) (fun _ => id) fun s mem x hit =>
      stores x (outside_iff.mpr fun q one other => by
        obtain ⟨u, two, part⟩ := sub q one
        exact h.away s mem u two x hit (part x other)) }
  obtain ⟨one, two, three, four⟩ := h.fresh s mem x hit
  exact ⟨one, two, by rwa [live], four⟩

/-- All ranges of the caches join the lists of `Now`. -/
private theorem Now.with_boxes (now : Now G S A sp depth w l new k m)
    (boxes : Boxes G S A sp l' bs txs hs more m) :
    Now G S A sp depth (w ++ boxCells bs) (l ++ (boxCells bs ++ (hs ++ more))) new k m :=
  { now with
    able := fun r mem => (List.mem_append.mp mem).elim (now.able r) (boxes.pool.able r)
    held := fun r mem => (List.mem_append.mp mem).elim (now.held r) fun mem =>
      (List.mem_append.mp mem).elim (boxes.pool.held r) (boxes.held r)
    mine := fun r mem => (List.mem_append.mp mem).elim (now.mine r) (boxes.pool.mine r) }

/-- They leave them again. -/
private theorem Now.drop_boxes {cs vs : List (Word × Nat)}
    (now : Now G S A sp depth (w ++ cs) (l ++ vs) new k m) : Now G S A sp depth w l new k m :=
  { now with
    able := fun r mem => now.able r (List.mem_append_left _ mem)
    held := fun r mem => now.held r (List.mem_append_left _ mem)
    mine := fun r mem => now.mine r (List.mem_append_left _ mem) }

private theorem changes_left {hs : List (Word × Nat)} (h : Changes w m m') :
    Changes (w ++ hs) m m' := h.mono fun _ => List.mem_append_left _

/-- The state behind the allocation of the frame. -/
theorem Ready.enter_boxes {depth : Nat} {n : Nat}
    (h : Ready G S r m (ws ++ boxCells bs) hs depth cost)
    (caches : List.Forall₂ (Caches G m hs) bs txs) (split : d + n ≤ depth) (even : n % 8 = 0)
    (at_ : sp = r 2 - BitVec.ofNat 64 n) :
    Now G S ⟨r 2, ws ++ boxCells bs, cost, m⟩ sp d ((sp, n) :: ws) ((sp, n) :: ws) [] cost m ∧
      Boxes G S ⟨r 2, ws ++ boxCells bs, cost, m⟩ sp ((sp, n) :: ws) bs txs hs [] m := by
  have now := h.enter split even at_
  have frame := h.frame (n := n) (by omega)
  rw [← at_] at frame
  have front {ys : List (Word × Nat)} : Covered ((sp, n) :: ws) ((sp, n) :: (ws ++ ys)) :=
    fun s mem => ⟨s, by rw [← List.cons_append]; exact List.mem_append_left _ mem, .refl⟩
  have apart := h.separate
  have away {xs ys zs : List (Word × Nat)} (h : Separate (xs ++ ys) zs) :
      ∀ s ∈ xs, Away s (ys ++ zs) := by
    induction xs with
    | nil => exact fun _ mem => nomatch mem
    | cons x xs ih =>
      refine List.forall_mem_cons.mpr ⟨fun t mem => h.1 t ?_, ih h.2⟩
      change t ∈ (xs ++ ys) ++ zs
      rw [List.append_assoc]
      exact List.mem_append_right _ mem
  have pairs {xs zs : List (Word × Nat)} (h : Separate xs zs) : xs.Pairwise Apart := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (fun t mem => h.1 t (List.mem_append_left _ mem)) (ih h.2)
  have value s (mem : s ∈ hs) : s ∈ ws ++ boxCells bs ++ hs := List.mem_append_right _ mem
  have cell s (mem : s ∈ boxCells bs) : s ∈ ws ++ boxCells bs ++ hs :=
    List.mem_append_left _ (List.mem_append_right _ mem)
  refine ⟨now.less front (by rw [List.append_assoc]; exact front) (fun _ mem => nomatch mem) le_rfl
    le_rfl, ?_⟩
  refine ⟨⟨fun s mem => h.able s (List.mem_append_right _ mem),
      fun s mem => now.held s (.tail _ (cell s mem)),
      fun s mem => now.mine s (.tail _ (List.mem_append_right _ mem)), fun s mem => ?_⟩, ?_, ?_,
    (fun _ mem => nomatch mem), ?_, (List.pairwise_append.mp (pairs apart)).2.1, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨(frame s (cell s mem)).symm, fun t two =>
      (away apart t two s (List.mem_append_left _ mem)).symm⟩
  · rw [List.append_nil]
    exact fun s mem => now.held s (.tail _ (value s mem))
  · rw [List.append_nil]
    exact fun s mem => List.forall_mem_cons.mpr ⟨(frame s (value s mem)).symm, fun t two =>
      (away apart t two s (List.mem_append_right _ mem)).symm⟩
  · rw [List.append_nil]
    exact fun s mem => apart.away s (List.mem_append_right _ mem)
  · rwa [List.append_nil]

/-- What a function that asks for ids does with the caches. The new objects are `new`. -/
structure NewCaches (G : Program) (m : Memory) (hs : List (Word × Nat)) (bs : List Word)
    (txs : List Tx) (new : List (Word × Nat)) (heap : Memory) : Prop where
  /-- The new objects are new. -/
  fresh : ∀ s ∈ new, Fresh G m heap [] s
  /-- The caches are right. -/
  caches : List.Forall₂ (Caches G heap (hs ++ new)) bs txs

/-- A call that may fill all caches. It may also write the ranges `ws`. -/
theorem leads_boxCall {out : List (Word × Nat) → (Nat → Word) → Memory → Prop}
    (now : Now G S A sp depth w l new k m) (boxes : Boxes G S A sp l bs txs hs more m)
    (call : Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost →
      Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ (ws ++ boxCells bs) cost fun q heap =>
        ∃ new, NewCaches G m' (hs ++ more) bs txs new heap ∧ out new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : d ≤ depth) (sub : Covered ws w) (use : Covered ws l)
    (apart : ws.Pairwise Apart) (cheap : cost ≤ k)
    (next : ∀ new' q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap → Spares l ws m' heap →
      Boxes G S A sp l bs txs hs (more ++ new') heap ∧ out new' q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  subst top
  have boxes := boxes.stores now.able inside stores
  have both := (now.stores stores).with_boxes boxes
  have far s (mem : s ∈ ws) : Away s (boxCells bs ++ (hs ++ more)) := fun t two => by
    obtain ⟨q, one, part⟩ := use s mem
    refine Apart.mono ?_ part
    exact (List.mem_append.mp two).elim (fun two => (boxes.pool.away t two q one).symm)
      fun two => (boxes.away t two q one).symm
  have ready : Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost := by
    refine both.ready .refl link rfl thread ?_ ?_ ?_ deep cheap (separate_of ?_ ?_)
    · exact fun s mem => (List.mem_append.mp mem).elim (fun mem => by
        obtain ⟨q, one, part⟩ := sub s mem
        exact ⟨q, List.mem_append_left _ one, part⟩)
          fun mem => ⟨s, List.mem_append_right _ mem, .refl⟩
    · exact fun s mem => (List.mem_append.mp mem).elim (fun mem => by
        obtain ⟨q, one, part⟩ := use s mem
        exact ⟨q, List.mem_append_left _ one, part⟩)
          fun mem => ⟨s, List.mem_append_right _ (List.mem_append_left _ mem), .refl⟩
    · exact fun s mem => ⟨s, List.mem_append_right _ (List.mem_append_right _ mem), .refl⟩
    · exact List.pairwise_append.mpr ⟨apart, boxes.apart, fun s one t two =>
        far s one t (List.mem_append_left _ two)⟩
    · exact fun s mem => (List.mem_append.mp mem).elim
        (fun mem t two => far s mem t (List.mem_append_right _ two)) (boxes.clear s)
  refine leads_go both (call ready) .refl rfl thread ?_ cheap
    fun q heap top thread was now still spares ⟨new', ⟨fresh, caches⟩, out⟩ frozen => ?_
  · exact fun s mem => (List.mem_append.mp mem).elim (fun mem => by
      obtain ⟨q, one, part⟩ := sub s mem
      exact ⟨q, List.mem_append_left _ one, part⟩)
        fun mem => ⟨s, List.mem_append_right _ mem, .refl⟩
  have grown s (mem : s ∈ new') := Now.grow (r := s) was now (fresh s mem) fun _ mem => by cases mem
  have away s (mem : s ∈ new') : Away s (l ++ (boxCells bs ++ (hs ++ more))) :=
    was.away (fresh s mem) (fun q one => ⟨q, one, .refl⟩) fun _ mem => by cases mem
  refine next new' q heap top thread was.drop_boxes now.drop_boxes still
    (fun s mem x hit off => ?_) ⟨?_, out⟩ frozen
  · refine spares s (List.mem_append_left _ mem) x hit (outside_iff.mpr fun u one other => ?_)
    rcases List.mem_append.mp one with one | one
    · exact outside_iff.mp off u one other
    · exact boxes.pool.away u one s mem x other hit
  have split s : s ∈ hs ++ (more ++ new') ↔ s ∈ hs ++ more ∨ s ∈ new' := by
    rw [← List.append_assoc, List.mem_append]
  exact {
    pool := { boxes.pool with
      held := fun s mem => now.held s (List.mem_append_right _ (List.mem_append_left _ mem)) }
    held := fun s mem => ((split s).mp mem).elim
      (fun mem => now.held s (List.mem_append_right _ (List.mem_append_right _ mem)))
      fun mem => (grown s mem).held s (.head _)
    away := fun s mem => ((split s).mp mem).elim (boxes.away s)
      fun mem t two => away s mem t (List.mem_append_left _ two)
    fresh := fun s mem => (List.mem_append.mp mem).elim
      (fun mem x hit => by
        obtain ⟨one, two, three, four⟩ := boxes.fresh s mem x hit
        refine ⟨one, two, ?_, four⟩
        exact (now.held s (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ mem))) x hit).live)
      fun mem => (grown s mem).made s (.head _)
    clear := fun c one s mem => ((split s).mp mem).elim (boxes.clear c one s) fun mem =>
      (away s mem c (List.mem_append_right _ (List.mem_append_left _ one))).symm
    apart := boxes.apart
    caches := by rwa [List.append_assoc] at caches }

/-- A call that does not know the caches keeps them. -/
theorem leads_boxes (now : Now G S A sp depth w l new k m)
    (boxes : Boxes G S A sp l bs txs hs more m)
    (call : Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ rs cost out))
    (stores : Changes w m m') (inside : Covered w l) (top : r 2 = sp) (thread : r 27 = G.thread)
    (sub : Covered rs w) (use : Covered rs l) (cheap : cost ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap → Spares l rs m' heap →
      Boxes G S A sp l bs txs hs more heap ∧ out q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  have boxes := boxes.stores now.able inside stores
  have both := (now.stores stores).with_boxes boxes
  refine leads_go both call .refl top thread (fun s mem => ?_) cheap
    fun q heap top thread was now still spares out frozen => ?_
  · obtain ⟨q, one, part⟩ := sub s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  have same s (mem : s ∈ boxCells bs ++ (hs ++ more)) : Same s m' heap := fun x hit =>
    spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u one other => by
      obtain ⟨v, two, part⟩ := use u one
      exact (List.mem_append.mp mem).elim
        (fun mem => boxes.pool.away s mem v two x hit (part x other))
        fun mem => boxes.away s mem v two x hit (part x other))
  refine next q heap top thread was.drop_boxes now.drop_boxes still
    (fun s mem => spares s (List.mem_append_left _ mem)) ⟨?_, out⟩ frozen
  exact {
    pool := { boxes.pool with
      held := fun s mem => now.held s (List.mem_append_right _ (List.mem_append_left _ mem)) }
    held := fun s mem => now.held s (List.mem_append_right _ (List.mem_append_right _ mem))
    away := boxes.away
    fresh := fun s mem x hit => by
      obtain ⟨one, two, three, four⟩ := boxes.fresh s mem x hit
      refine ⟨one, two, ?_, four⟩
      exact (now.held s (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ mem))) x hit).live
    clear := boxes.clear
    apart := boxes.apart
    caches := caches_same boxes.caches (fun c mem => same c (List.mem_append_left _ mem))
      (fun _ => id) fun s mem => same s (List.mem_append_right _ mem) }

/-- One entry of the lists. -/
theorem caches_at {b : Word} {tx : Tx} {i : Nat} (h : List.Forall₂ (Caches G m hs) bs txs)
    (one : bs[i]? = some b) (two : txs[i]? = some tx) : Caches G m hs b tx := by
  induction h generalizing i with
  | nil => simp at one
  | cons first _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at one two
      exact one ▸ two ▸ first
    | succ i => exact ih (by simpa using one) (by simpa using two)

/-- One structure has new caches. The others are the same. -/
theorem caches_set {hs' : List (Word × Nat)} {b : Word} {tx : Tx} {i : Nat}
    (h : List.Forall₂ (Caches G m hs) bs txs) (one : bs[i]? = some b) (two : txs[i]? = some tx)
    (apart : (boxCells bs).Pairwise Apart)
    (cells : ∀ c ∈ boxCells bs, Apart (b + 8#64, 24) c → Same c m m') (more : hs ⊆ hs')
    (kept : ∀ s ∈ hs, Same s m m') (first : Caches G m' hs' b tx) :
    List.Forall₂ (Caches G m' hs') bs txs := by
  induction h generalizing i with
  | nil => exact .nil
  | @cons c y bs txs head tail ih =>
    rw [boxCells, List.map_cons] at apart cells
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp apart
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at one two
      subst one two
      exact .cons first (caches_same tail (fun s mem => cells s (.tail _ mem) (apart s mem)) more
        kept)
    | succ i =>
      rw [List.getElem?_cons_succ] at one two
      have mem : (b + 8#64, 24) ∈ boxCells bs := List.mem_map.mpr ⟨b, List.mem_of_getElem? one, rfl⟩
      exact .cons (head.same (cells _ (.head _) (apart _ mem).symm) more kept)
        (ih one two rest fun s mem => cells s (.tail _ mem))

/-- What Hash or WitnessHash of one structure does with the caches of all. -/
structure BoxId (G : Program) (hs : List (Word × Nat)) (h : Hash256) (new : List (Word × Nat))
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The result is one of the objects. -/
  mem : (q 10, 32) ∈ hs ++ new
  /-- It can be read. -/
  shown : Shown G.p.readable 1 (q 10, 32)
  /-- It has the hash. -/
  value : Symbolic.Bytes heap (q 10) h.bytes

/-- A call that asks the structure at `b` for a hash. -/
theorem leads_boxId {b : Word} {tx : Tx} {i : Nat} {h : Hash256}
    (now : Now G S A sp depth w l new k m) (boxes : Boxes G S A sp l bs txs hs more m)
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
      Boxes G S A sp l bs txs hs (more ++ new') heap ∧ BoxId G (hs ++ more) h new' q heap →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  have after := boxes.stores now.able inside stores
  have mem : (b + 8#64, 24) ∈ boxCells bs := List.mem_map.mpr ⟨b, List.mem_of_getElem? one, rfl⟩
  refine leads_boxCall (ws := [(sp + 8#64, 8)]) (d := d) (cost := cost)
    (out := fun new q heap => BoxId G (hs ++ more) h new q heap) now boxes (fun ready => ?_)
    stores inside link top thread deep sub use (List.pairwise_singleton _ _) cheap next
  have inner : Covered [(sp + 8#64, 8), (b + 8#64, 24)] ([(sp + 8#64, 8)] ++ boxCells bs) := by
    simp only [Covered, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨_, .head _, .refl⟩, _, .tail _ mem, .refl⟩
  have part := ready.separate.away
  refine (call (ready.less inner (fun s mem => ⟨s, List.mem_append_right _ mem, .refl⟩) ?_ le_rfl
    le_rfl) (caches_at after.caches one two)).mono fun t back => back.widen ready inner le_rfl
      fun q heap ⟨new, result⟩ spares kept => ⟨new, ⟨result.fresh, ?_⟩, result.mem, result.shown,
        result.value⟩
  · refine separate_of ?_ ?_
    · exact List.pairwise_cons.mpr ⟨fun s one => by
        obtain rfl := List.mem_singleton.mp one
        exact ready.separate.1 _ (List.mem_append_left _ mem), List.pairwise_singleton _ _⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨part _ (.head _), part _ (.tail _ mem)⟩
  · refine caches_set after.caches one two after.apart (fun c other far => ?_)
      (fun s mem => List.mem_append_left _ mem) kept result.caches
    intro x hit
    refine spares c (.tail _ other) x hit (outside_iff.mpr ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fun bad => ready.separate.1 _ (List.mem_append_left _ other) x bad hit,
      fun bad => far x bad hit⟩

end BtcLean.Impl.ISA.RV64.Go
