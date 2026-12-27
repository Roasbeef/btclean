import BtcLean.Impl.ISA.X86.Chain.Go.Boxes

/-!
  # A call that may leave wrong caches on x86-64

  A function that finds an error may stop before it has filled the caches. The caller
  returns the error and does not read the caches again.

  Checked claims:
  * `leads_boxDrop`: the caller keeps all that it knows except for the caches.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : X86.Go.Program} {S : Given} {A : Activation} {sp pc fs : Word} {t : Word × Nat}
  {depth d k cost : Nat} {w l new hs more ws : List (Word × Nat)} {m m' : Memory}
  {r : Nat → Word} {f : Flags} {post : State → Prop} {out : (Nat → Word) → Memory → Prop}
  {bs : List Word} {txs : List Tx}

/-- A call that may write the caches. The caller forgets them. -/
theorem leads_boxDrop (now : Now G.base S A sp depth w (t :: l) new k m)
    (boxes : Boxes G.base S A sp l bs txs hs more m) (far : Away t (boxCells bs))
    (call : X86.Go.Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost →
      List.Forall₂ (Caches G.base m' (hs ++ more)) bs txs →
      Leads G.p G.lib ⟨pc, r, f, m', fs⟩
        (Returned G ⟨pc, r, f, m', fs⟩ (ws ++ boxCells bs) cost out))
    (stores : Changes w m m') (inside : Covered w l) (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (spot : Covered [(sp, 8)] l) (clear : Away (sp, 8) ws)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : d ≤ depth) (sub : Covered ws w) (use : Covered ws l)
    (apart : ws.Pairwise Apart) (cheap : cost ≤ k)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) ws m' heap → out q heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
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
  refine leads_go both (call ready boxes.caches) .refl rfl sub' cheap
    fun q g heap top same forward was now still spares out frozen => ?_
  refine next q g heap top same forward was.drop_boxes now.drop_boxes still
    (fun s mem x hit off => ?_) out frozen
  refine spares s (List.mem_append_left _ mem) x hit (outside_iff.mpr fun u one other => ?_)
  rcases List.mem_append.mp one with one | one
  · exact outside_iff.mp off u one other
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact far u one x hit other
    · exact boxes.pool.away u one s mem x other hit

end BtcLean.Impl.ISA.X86.Go
