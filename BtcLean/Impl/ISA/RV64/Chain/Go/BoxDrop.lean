import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes

/-!
  # A call that may leave wrong caches

  A function that finds an error may stop before it has filled the caches. The caller
  returns the error and does not read the caches again.

  Checked claims:
  * `leads_boxDrop`: the caller keeps all that it knows except for the caches.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp pc : Word}
  {depth d k cost : Nat} {w l new hs more ws : List (Word × Nat)} {m m' : Memory}
  {r : Nat → Word} {post : State → Prop} {out : (Nat → Word) → Memory → Prop} {bs : List Word}
  {txs : List Tx}

/-- A call that may write the caches. The caller forgets them. -/
theorem leads_boxDrop (now : Now G S A sp depth w l new k m)
    (boxes : Boxes G S A sp l bs txs hs more m)
    (call : Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost →
      List.Forall₂ (Caches G m' (hs ++ more)) bs txs →
      Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ (ws ++ boxCells bs) cost out))
    (stores : Changes w m m') (inside : Covered w l) (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : d ≤ depth) (sub : Covered ws w) (use : Covered ws l)
    (apart : ws.Pairwise Apart) (cheap : cost ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new (k - cost) heap →
      Still S.I S.start heap → Spares l ws m' heap → out q heap → Frozen G.p m' heap →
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
  refine leads_go both (call ready boxes.caches) .refl rfl thread ?_ cheap
    fun q heap top thread was now still spares out frozen => ?_
  · exact fun s mem => (List.mem_append.mp mem).elim (fun mem => by
      obtain ⟨q, one, part⟩ := sub s mem
      exact ⟨q, List.mem_append_left _ one, part⟩)
        fun mem => ⟨s, List.mem_append_right _ mem, .refl⟩
  refine next q heap top thread now.drop_boxes still (fun s mem x hit off => ?_) out frozen
  refine spares s (List.mem_append_left _ mem) x hit (outside_iff.mpr fun u one other => ?_)
  rcases List.mem_append.mp one with one | one
  · exact outside_iff.mp off u one other
  · exact boxes.pool.away u one s mem x other hit

end BtcLean.Impl.ISA.RV64.Go
