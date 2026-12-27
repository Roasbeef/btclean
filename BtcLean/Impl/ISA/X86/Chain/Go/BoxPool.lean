import BtcLean.Impl.ISA.RV64.Chain.Go.BoxPool
import BtcLean.Impl.ISA.X86.Chain.Go.Boxes
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls

/-!
  # Go maps next to the cached ids on x86-64

  btcd's checkBlockSanity asks for the ids of all transactions and puts them
  into a map. The map lies in a pool of ranges. The caches lie in other ranges.
  The theorems here are those about the map and about the caches, for a function
  that has both. The range `t` is the return address of the function.

  Checked claims:
  * `leads_findBox`: `mapaccess2` keeps the caches.
  * `leads_insertBox`: `mapassign` keeps the caches.
  * `leads_idBox`: a call that asks for an id keeps the map.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Activation SetView Pool Now Held Boxes Caches keyAt boxCells)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {V : SetView} {sp pc p fs : Word}
  {depth d k cost n g e c N : Nat} {w l new hs more ms ps rs : List (Word × Nat)} {t : Word × Nat}
  {m m' heap : Memory} {r : Nat → Word} {f : Flags} {post : State → Prop} {bs : List Word}
  {txs : List Tx} {K : Finset (List (BitVec 8))} {b : List (BitVec 8)}

/-- The caches and their values are the same behind a call. -/
theorem boxes_again (was : Boxes G.base S A sp l bs txs hs more m)
    (now : Now G.base S A sp depth (w ++ boxCells bs) (t :: l ++ (boxCells bs ++ (hs ++ more)))
      new k heap)
    (same : ∀ s ∈ boxCells bs ++ (hs ++ more), Same s m heap) :
    Boxes G.base S A sp l bs txs hs more heap :=
  was.again (now.less (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, .tail _ mem, .refl⟩)
    (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl) same

private theorem covered_left {l' : List (Word × Nat)} (h : Covered rs w) : Covered rs (w ++ l') :=
  fun r mem => by
    obtain ⟨q, one, part⟩ := h r mem
    exact ⟨q, List.mem_append_left _ one, part⟩

private theorem covered_tail (h : Covered rs l) : Covered rs (t :: l) := fun r mem => by
  obtain ⟨q, one, part⟩ := h r mem
  exact ⟨q, .tail _ one, part⟩

private theorem spares_left {l' : List (Word × Nat)} (h : Spares (l ++ l') rs m m') :
    Spares l rs m m' := fun r mem => h r (List.mem_append_left _ mem)

private theorem spares_tail (h : Spares (t :: l) rs m m') : Spares l rs m m' :=
  fun r mem => h r (.tail _ mem)

/-- `mapaccess2` looks for a key and keeps the caches. -/
theorem leads_findBox (lib : SetLibrary G V) (now : Now G.base S A sp depth w (t :: l) new k m)
    (boxes : Boxes G.base S A sp l bs txs hs more m) (pool : Pool G.base S A sp (t :: l) ms m)
    (cross : ∀ s ∈ ms, Away s (boxCells bs ++ (hs ++ more))) (inside : Covered w l)
    (type : (r 0, n, g) ∈ setTypes)
    (map : V.holds (r 0) m' (r 3) (ps ++ ms) K c) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth) (clear : Away (sp, 8) [(sp + 8#64, 24)])
    (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (own : Covered ps l) (key : Held G.base sp m (r 1, n))
    (bytes : keyAt m' (r 1) n = b) (shown : Shown (reads G.p) 1 (r 1, n))
    (far : Away (sp + 8#64, 24) ((r 1, n) :: ps))
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new k heap →
      Still S.I S.start heap → Spares (t :: l) [(sp + 8#64, 24)] m' heap →
      Boxes G.base S A sp l bs txs hs more heap ∧
        (∀ s ∈ boxCells bs ++ (hs ++ more), Same s m' heap) ∧
        Pool G.base S A sp (t :: l) ms heap ∧ V.holds (r 0) heap (r 3) (ps ++ ms) K c ∧
          (q 3).setWidth 8 = (if b ∈ K then 1#8 else 0#8) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x410de0#64, r, f, m', fs⟩ post := by
  refine leads_find lib (now.with_boxes boxes) (pool.beside cross) type map
    (stores.mono fun _ => List.mem_append_left _) link high forward low_zero high_zero top thread
    deep clear (covered_left sub) (covered_left (covered_tail use))
    (covered_left (covered_tail own)) key bytes shown far
    fun q g heap top' keeps forward was now' still spares ⟨pool', map, found⟩ frozen => ?_
  have boxes := boxes.stores now.able inside stores
  have same := boxes.spared use (spares_tail (l := l ++ _) spares)
  exact next q g heap top' keeps forward was.drop_boxes now'.drop_boxes still (spares_left spares)
    ⟨boxes_again boxes now' same, same,
      { pool' with away := fun s mem q one => pool'.away s mem q (List.mem_append_left _ one) },
      map, found⟩ frozen

/-- `mapassign` adds a key and keeps the caches. -/
theorem leads_insertBox (lib : SetLibrary G V)
    (now : Now G.base S A sp depth w (t :: l) new (e + (V.total N - c)) m)
    (boxes : Boxes G.base S A sp l bs txs hs more m) (pool : Pool G.base S A sp (t :: l) ms m)
    (cross : ∀ s ∈ ms, Away s (boxCells bs ++ (hs ++ more))) (inside : Covered w l)
    (type : (r 0, n, g) ∈ setTypes)
    (map : V.holds (r 0) m' (r 3) (ps ++ ms) K c) (few : K.card < N) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth) (clear : Away (sp, 8) [(sp + 8#64, 24)])
    (sub : Covered ((sp + 8#64, 24) :: ps) w)
    (use : Covered ((sp + 8#64, 24) :: ps) l) (key : Held G.base sp m (r 1, n))
    (bytes : keyAt m' (r 1) n = b) (shown : Shown (reads G.p) 1 (r 1, n))
    (far : Away (sp + 8#64, 24) ((r 1, n) :: ps)) (near : Away (r 1, n) ps)
    (nearer : Away (r 1, n) ms)
    (next : ∀ ms' c' q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new (e + (V.total N - c)) m' →
      Now G.base S A sp depth w (t :: l) new (e + (V.total N - c')) heap →
      Still S.I S.start heap → Spares (t :: l) ((sp + 8#64, 24) :: ps) m' heap →
      Boxes G.base S A sp l bs txs hs more heap ∧ Pool G.base S A sp (t :: l) ms' heap ∧
        (∀ s ∈ ms', Away s (boxCells bs ++ (hs ++ more))) ∧
          V.holds (r 0) heap (r 3) (ps ++ ms') (insert b K) c' ∧
            Shown (reads G.p) 1 (q 0, 1) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x4110e0#64, r, f, m', fs⟩ post := by
  refine leads_insert lib (now.with_boxes boxes) (pool.beside cross) type map few
    (stores.mono fun _ => List.mem_append_left _) link high forward low_zero high_zero top thread
    deep clear (covered_left sub) (covered_left (covered_tail use)) key bytes shown far near nearer
    fun ms' c' q g heap top' keeps forward was now' still spares ⟨pool', map, elem⟩ frozen => ?_
  have boxes := boxes.stores now.able inside stores
  exact next ms' c' q g heap top' keeps forward was.drop_boxes now'.drop_boxes still
    (spares_left spares)
    ⟨boxes_again boxes now' (boxes.spared use (spares_tail (l := l ++ _) spares)),
      { pool' with away := fun s mem q one => pool'.away s mem q (List.mem_append_left _ one) },
      fun s mem q one => pool'.away s mem q (List.mem_append_right _ one), map, elem⟩ frozen

/-- A call that asks the structure at `b` for a hash and keeps the map. -/
theorem leads_idBox {b : Word} {tx : Tx} {i : Nat} {h : Hash256}
    (now : Now G.base S A sp depth w (t :: l) new k m)
    (boxes : Boxes G.base S A sp l bs txs hs more m) (pool : Pool G.base S A sp (t :: l) ms m)
    (cross : ∀ s ∈ ms, Away s (boxCells bs ++ (hs ++ more))) (away : Away t (boxCells bs))
    (one : bs[i]? = some b) (two : txs[i]? = some tx)
    (call : Ready G S r m' [(sp + 8#64, 8), (b + 8#64, 24)] (hs ++ more) d cost →
      Caches G.base m' (hs ++ more) b tx →
      Leads G.p G.lib ⟨pc, r, f, m', fs⟩
        (Returned G ⟨pc, r, f, m', fs⟩ [(sp + 8#64, 8), (b + 8#64, 24)] cost
          fun q heap => ∃ new, IdResult G m' (hs ++ more) b tx h new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (spot : Covered [(sp, 8)] l)
    (clear : Away (sp, 8) [(sp + 8#64, 8)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (deep : d ≤ depth)
    (sub : Covered [(sp + 8#64, 8)] w) (use : Covered [(sp + 8#64, 8)] l) (cheap : cost ≤ k)
    (next : ∀ new' q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) [(sp + 8#64, 8)] m' heap →
      Boxes G.base S A sp l bs txs hs (more ++ new') heap ∧
        Pool G.base S A sp (t :: l) ms heap ∧ (∀ s ∈ ms, Same s m' heap) ∧
          (∀ s ∈ ms, Away s (boxCells bs ++ (hs ++ (more ++ new')))) ∧
            (q 0, 32) ∈ hs ++ more ++ new' ∧ Shown (reads G.p) 1 (q 0, 32) ∧
              Symbolic.Bytes heap (q 0) h.bytes →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  have all : Boxes G.base S A sp (l ++ ms) bs txs hs more m := { boxes with
    pool := { boxes.pool with
      away := fun s mem q one => (List.mem_append.mp one).elim (boxes.pool.away s mem q)
        fun one => (cross q one s (List.mem_append_left _ mem)).symm }
    away := fun s mem q one => (List.mem_append.mp one).elim (boxes.away s mem q)
      fun one => (cross q one s (List.mem_append_right _ mem)).symm }
  refine leads_boxId (l := l ++ ms) (now.with_pool pool) all away one two call
    (stores.mono fun _ => List.mem_append_left _) (fun s mem => ?_) link high (covered_left spot)
    clear forward low_zero high_zero top thread deep (covered_left sub) (covered_left use) cheap
    fun new' q g heap top' keeps forward was now' still spares ⟨boxes', id⟩ frozen => ?_
  · refine (List.mem_append.mp mem).elim (fun mem => covered_left inside s mem) fun mem =>
      ⟨s, List.mem_append_right _ mem, .refl⟩
  · have now' : Now G.base S A sp depth (w ++ ms) (t :: l ++ ms) new (k - cost) heap := now'
    refine next new' q g heap top' keeps forward (Now.drop_pool (l := t :: l) was) now'.drop_pool
      still (spares_left (l := t :: l) spares)
      ⟨boxes'.less fun s mem => ⟨s, List.mem_append_left _ mem, .refl⟩, now'.pool pool.away,
        fun s mem x hit => ?_, fun s mem q one => ?_, id⟩ frozen
    · refine spares s (List.mem_append_right (t :: l) mem) x hit
        (outside_iff.mpr fun u one other => ?_)
      obtain ⟨v, two, part⟩ := covered_tail use u one
      exact pool.away s mem v two x hit (part x other)
    · exact ((List.mem_append.mp one).elim (fun one => boxes'.pool.away q one s)
        (fun one => boxes'.away q one s) (List.mem_append_right _ mem)).symm

end BtcLean.Impl.ISA.X86.Go
