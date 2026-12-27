import BtcLean.Impl.ISA.RV64.WireRestore
import BtcLean.Impl.ISA.RV64.WireStand

/-!
  # A buffer that a serializer routine takes and gives back on RV64

  The routines around the wire writers get their buffers from the runtime.
  Their callers see only the object behind the writer change.

  Checked claims:
  * An unused buffer becomes an object of the routine.
  * A nested wire writer keeps the known words above its spill area.
  * After the routine gave the buffer back, no trace of it is left.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Layout)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {S : Spot} {link b : Word}
  {first m m' heap : Memory} {l l' : Fields} {cost more j : Nat} {msg out : List UInt8}
  {u t : State}

namespace Stand

/-- The facts that a nested wire writer needs. -/
theorem desk (h : Stand p H L S [(S.b, 8)] link first l cost msg m) (lined : S.b.toNat % 8 = 0) :
    Desk p H S L.frame L.args link first cost msg m := ⟨h.bench, lined⟩

/-- The routine takes an unused buffer. -/
theorem borrow (h : Stand p H L S [] link first l cost msg m) (grant : Granted p H b 8 first m)
    (base : Line p H S (L.frame + 8 + L.args) msg first)
    (same : S.port.parts m = S.port.parts first) :
    Stand p H L (S.take b) [(b, 8)] link m l 0 msg m where
  bench := .start (S := S.take b) ⟨h.bench.frame, h.bench.table, h.bench.sink⟩
    (List.forall_mem_singleton.mpr
      (.fresh base.frame grant.2.1 grant.2.2.1 grant.2.2.2.1 grant.2.2.2.2))
    (List.forall_mem_singleton.mpr fun r mem => by
      change r ∈ S.port.parts m at mem
      rw [same] at mem
      exact (base.sink.owned r mem).miss grant.2.2.2.1)
    (fun _ _ => rfl) h.bench.link
  held := ⟨h.held.kept, h.held.writes⟩

/-- A nested wire writer keeps the known words above its spill area. -/
theorem nest (h : Stand p H L S [(S.b, 8)] link first l cost msg m)
    (lined : S.b.toNat % 8 = 0) (w : Wrote p H S j more out u t) (mem : u.mem = m)
    (avoid : Avoid l [(8, j)] L.top) (fits : 8 + j ≤ L.frame) :
    Stand p H L S [(S.b, 8)] link first l (cost + more) out t.mem := by
  have next := (h.desk lined).nest w mem fits
  refine ⟨next.toBench, ⟨next.frame, .refl, fun q one => ?_, h.held.kept.inside⟩, fun _ _ => rfl⟩
  have away := (avoid q one).2 _ (.head _)
  subst mem
  refine (h.bench.slot w.effect (h.held.kept.inside q one) fun r mem => ?_).trans
    (h.held.kept.holds q one)
  simp only [Spot.marks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with part | rfl | rfl
  · exact .inl part
  · exact .inr (.inl (.head _))
  exact .inr (.inr ⟨8, rfl, away.2, away.1⟩)

/-- The routine gives the buffer back. -/
theorem restore (h : Stand p H L S [] link first l cost msg m) (grant : Granted p H b 8 first m)
    (k : Stand p H L (S.take b) [(b, 8)] link m l' more out m')
    (gift : GoGift p writerAssert H S.sp b 8 [] 0 m' heap) :
    Stand p H L S [] link first l' (cost + more) out heap := by
  have bench := h.bench.restore grant k.bench gift
  exact ⟨bench, ⟨bench.frame, .refl, fun q mem => (k.bench.stay gift
      (k.held.kept.inside q mem)).trans
    (k.held.kept.holds q mem), k.held.kept.inside⟩, fun _ _ => rfl⟩

end Stand

end BtcLean.Impl.ISA.RV64.Wire
