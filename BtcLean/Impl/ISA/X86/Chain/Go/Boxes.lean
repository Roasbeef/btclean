import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.X86.Chain.Go.IdResult
import BtcLean.Impl.ISA.X86.Chain.Go.Narrow
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The cached hashes of all transactions of a block in btcd on x86-64

  The predicate `Boxes` of the RV64 proof says that a function may fill the caches
  of all structures btcutil.Tx of a block. The return address of the function is a
  range that it only reads. Only the caches must stay away from it, so it is not in
  the list of `Boxes`.

  Checked claims:
  * `leads_boxes`: a call that does not know the caches keeps them.
  * `leads_boxCall`: a call that may fill all caches.
  * `leads_boxId`: a call that asks one structure for a hash.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : X86.Go.Program} {S : Given} {A : Activation} {sp pc fs : Word} {t : Word × Nat}
  {depth d k cost : Nat} {w l new hs more rs ws : List (Word × Nat)} {m m' : Memory}
  {r : Nat → Word} {f : Flags} {post : State → Prop} {out : (Nat → Word) → Memory → Prop}
  {bs : List Word} {txs : List Tx}

private theorem changes_left {hs : List (Word × Nat)} (h : Changes w m m') :
    Changes (w ++ hs) m m' := h.mono fun _ => List.mem_append_left _

/-- The state behind the allocation of the frame. -/
theorem Ready.enter_boxes {n : Nat} (h : X86.Go.Ready G S r m (ws ++ boxCells bs) hs depth cost)
    (caches : List.Forall₂ (Caches G.base m hs) bs txs) (split : d + n ≤ depth) (even : n % 8 = 0)
    (at_ : sp = r 4 - BitVec.ofNat 64 n) :
    Now G.base S ⟨r 4, ws ++ boxCells bs, cost, m⟩ sp d ((sp, n) :: ws)
        ((r 4, 8) :: (sp, n) :: ws) [] cost m ∧
      Boxes G.base S ⟨r 4, ws ++ boxCells bs, cost, m⟩ sp ((sp, n) :: ws) bs txs hs [] m := by
  have now := h.enter split even at_
  have frame := h.frame (n := n) (by omega)
  rw [← at_] at frame
  have front {xs ys : List (Word × Nat)} : Covered xs (xs ++ ys) :=
    fun s mem => ⟨s, List.mem_append_left _ mem, .refl⟩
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
  have cell s (mem : s ∈ boxCells bs) : s ∈ ws ++ boxCells bs ++ (r 4, 8) :: hs :=
    List.mem_append_left _ (List.mem_append_right _ mem)
  have value s (mem : s ∈ hs) : s ∈ ws ++ boxCells bs ++ (r 4, 8) :: hs :=
    List.mem_append_right _ (.tail _ mem)
  refine ⟨now.less (by rw [← List.cons_append]; exact front) ?_ (fun _ mem => nomatch mem) le_rfl
    le_rfl, ?_⟩
  · refine List.forall_mem_cons.mpr ⟨⟨_, .tail _ (List.mem_append_right _ (.head _)), .refl⟩, ?_⟩
    rw [List.append_assoc, ← List.cons_append]
    exact front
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

/-- A call that may fill all caches. It may also write the ranges `ws`. -/
theorem leads_boxCall {out : List (Word × Nat) → (Nat → Word) → Memory → Prop}
    (now : Now G.base S A sp depth w (t :: l) new k m)
    (boxes : Boxes G.base S A sp l bs txs hs more m) (far : Away t (boxCells bs))
    (call : X86.Go.Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost →
      Leads G.p G.lib ⟨pc, r, f, m', fs⟩
        (Returned G ⟨pc, r, f, m', fs⟩ (ws ++ boxCells bs) cost fun q heap =>
          ∃ new, NewCaches G.base m' (hs ++ more) bs txs new heap ∧ out new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (spot : Covered [(sp, 8)] l) (clear : Away (sp, 8) ws)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : d ≤ depth) (sub : Covered ws w) (use : Covered ws l)
    (apart : ws.Pairwise Apart) (cheap : cost ≤ k)
    (next : ∀ new' q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) ws m' heap →
      Boxes G.base S A sp l bs txs hs (more ++ new') heap ∧ out new' q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  subst top
  have boxes := boxes.stores now.able inside stores
  have both := (now.stores stores).with_boxes boxes
  have off s (mem : s ∈ ws) : Away s (boxCells bs ++ (hs ++ more)) := fun t two => by
    obtain ⟨q, one, part⟩ := use s mem
    refine Apart.mono ?_ part
    exact (List.mem_append.mp two).elim (fun two => (boxes.pool.away t two q one).symm)
      fun two => (boxes.away t two q one).symm
  have wide {xs vs : List (Word × Nat)} {us : List (Word × Nat)} (h : Covered ws xs) :
      Covered (ws ++ us) (xs ++ (us ++ vs)) := fun s mem => (List.mem_append.mp mem).elim
    (fun mem => by
      obtain ⟨q, one, part⟩ := h s mem
      exact ⟨q, List.mem_append_left _ one, part⟩)
    fun mem => ⟨s, List.mem_append_right _ (List.mem_append_left _ mem), .refl⟩
  have sub' : Covered (ws ++ boxCells bs) (w ++ boxCells bs) := by
    simpa only [List.append_nil] using wide (vs := []) (us := boxCells bs) sub
  have use' : Covered ws (t :: l) := fun s mem => by
    obtain ⟨q, one, part⟩ := use s mem
    exact ⟨q, .tail _ one, part⟩
  have ready : X86.Go.Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost := by
    refine leads_ready both .refl link high ?_ forward low_zero high_zero rfl thread sub'
      (wide use') ?_ deep cheap (separate_of ?_ ?_)
    · refine fun s mem => (List.mem_append.mp mem).elim (clear s) fun mem => ?_
      obtain ⟨q, one, part⟩ := spot _ (.head _)
      exact Apart.mono (boxes.pool.away s mem q one).symm part
    · exact fun s mem => ⟨s, List.mem_append_right _ (List.mem_append_right _ mem), .refl⟩
    · exact List.pairwise_append.mpr ⟨apart, boxes.apart, fun s one t two =>
        off s one t (List.mem_append_left _ two)⟩
    · exact fun s mem => (List.mem_append.mp mem).elim
        (fun mem t two => off s mem t (List.mem_append_right _ two)) (boxes.clear s)
  refine leads_go both (call ready) .refl rfl sub' cheap
    fun q g heap top same forward was now still spares ⟨new', ⟨fresh, caches⟩, out⟩ frozen => ?_
  have grown s (mem : s ∈ new') := Now.grow (r := s) was now (fresh s mem) fun _ mem => by cases mem
  have away s (mem : s ∈ new') : Away s (t :: l ++ (boxCells bs ++ (hs ++ more))) :=
    was.away (fresh s mem) (fun q one => ⟨q, one, .refl⟩) fun _ mem => by cases mem
  refine next new' q g heap top same forward was.drop_boxes now.drop_boxes still
    (fun s mem x hit off => ?_) ⟨?_, out⟩ frozen
  · refine spares s (List.mem_append_left _ mem) x hit (outside_iff.mpr fun u one other => ?_)
    rcases List.mem_append.mp one with one | one
    · exact outside_iff.mp off u one other
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact far u one x hit other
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
      fun mem t two => away s mem t (List.mem_append_left _ (.tail _ two))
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
theorem leads_boxes (now : Now G.base S A sp depth w (t :: l) new k m)
    (boxes : Boxes G.base S A sp l bs txs hs more m)
    (call : Leads G.p G.lib ⟨pc, r, f, m', fs⟩ (Returned G ⟨pc, r, f, m', fs⟩ rs cost out))
    (stores : Changes w m m') (inside : Covered w l) (top : r 4 = sp)
    (sub : Covered rs w) (use : Covered rs l) (cheap : cost ≤ k)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) rs m' heap → Boxes G.base S A sp l bs txs hs more heap ∧ out q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  have boxes := boxes.stores now.able inside stores
  have both := (now.stores stores).with_boxes boxes
  refine leads_go both call .refl top (fun s mem => ?_) cheap
    fun q g heap top keeps forward was now still spares out frozen => ?_
  · obtain ⟨q, one, part⟩ := sub s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  have same s (mem : s ∈ boxCells bs ++ (hs ++ more)) : Same s m' heap := fun x hit =>
    spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u one other => by
      obtain ⟨v, two, part⟩ := use u one
      exact (List.mem_append.mp mem).elim
        (fun mem => boxes.pool.away s mem v two x hit (part x other))
        fun mem => boxes.away s mem v two x hit (part x other))
  refine next q g heap top keeps forward was.drop_boxes now.drop_boxes still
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

/-- A call that asks the structure at `b` for a hash. -/
theorem leads_boxId {b : Word} {tx : Tx} {i : Nat} {h : Hash256}
    (now : Now G.base S A sp depth w (t :: l) new k m)
    (boxes : Boxes G.base S A sp l bs txs hs more m) (far : Away t (boxCells bs))
    (one : bs[i]? = some b) (two : txs[i]? = some tx)
    (call : X86.Go.Ready G S r m' [(sp + 8#64, 8), (b + 8#64, 24)] (hs ++ more) d cost →
      Caches G.base m' (hs ++ more) b tx →
      Leads G.p G.lib ⟨pc, r, f, m', fs⟩
        (Returned G ⟨pc, r, f, m', fs⟩ [(sp + 8#64, 8), (b + 8#64, 24)] cost
          fun q heap => ∃ new, X86.Go.IdResult G m' (hs ++ more) b tx h new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (spot : Covered [(sp, 8)] l)
    (clear : Away (sp, 8) [(sp + 8#64, 8)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (deep : d ≤ depth)
    (sub : Covered [(sp + 8#64, 8)] w) (use : Covered [(sp + 8#64, 8)] l) (cheap : cost ≤ k)
    (next : ∀ new' q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) [(sp + 8#64, 8)] m' heap →
      Boxes G.base S A sp l bs txs hs (more ++ new') heap ∧ (q 0, 32) ∈ hs ++ more ++ new' ∧
        Shown (reads G.p) 1 (q 0, 32) ∧ Symbolic.Bytes heap (q 0) h.bytes →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  have after := boxes.stores now.able inside stores
  have mem : (b + 8#64, 24) ∈ boxCells bs := List.mem_map.mpr ⟨b, List.mem_of_getElem? one, rfl⟩
  refine leads_boxCall (ws := [(sp + 8#64, 8)]) (d := d) (cost := cost)
    (out := fun new q heap => (q 0, 32) ∈ hs ++ more ++ new ∧ Shown (reads G.p) 1 (q 0, 32) ∧
      Symbolic.Bytes heap (q 0) h.bytes) now boxes far (fun ready => ?_)
    stores inside link high spot clear forward low_zero high_zero top thread deep sub use
    (List.pairwise_singleton _ _) cheap next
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

end BtcLean.Impl.ISA.X86.Go
