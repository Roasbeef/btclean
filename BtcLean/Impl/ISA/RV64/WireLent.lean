import BtcLean.Impl.ISA.RV64.WireStand

/-!
  # A buffer that a serializer routine takes and gives back on RV64

  The routines around the wire writers get their buffers from the runtime.
  Their callers see only the digest change.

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

/-- The same frame with another buffer. -/
abbrev Spot.take (S : Spot) (b : Word) : Spot := { S with b := b }

variable {p : Permissions} {H : GoHeap} {L : Layout} {S : Spot} {link b : Word}
  {first m m' heap : Memory} {l l' : Fields} {cost more j : Nat} {msg out : List UInt8}
  {u t : State}

namespace Stand

/-- The facts that a nested wire writer needs. -/
theorem desk (h : Stand p H L S [(S.b, 8)] link first l cost msg m) (lined : S.b.toNat % 8 = 0)
    (gap : DisjointRead S.b 8 S.d 120) : Desk p H S L.frame L.args link first cost msg m :=
  ⟨h.bench, lined, gap⟩

/-- The routine takes an unused buffer. -/
theorem borrow (h : Stand p H L S [] link first l cost msg m) (grant : Granted p H b 8 first m)
    (base : Line p H S (L.frame + 8 + L.args) msg first) :
    Stand p H L (S.take b) [(b, 8)] link m l 0 msg m ∧ DisjointRead b 8 S.d 120 :=
  have gap := base.sink.miss grant.2.2.2.1
  have pen : Pen p H (S.take b) (L.frame + 8 + L.args) msg m := {
    toLine := ⟨h.bench.frame, h.bench.table, h.bench.sink⟩
    buf := .fresh base.frame grant.2.1 grant.2.2.1 grant.2.2.2.1 grant.2.2.2.2
    lined := grant.1 rfl
    gap := gap }
  ⟨⟨(Desk.start pen (fun _ _ => rfl) h.bench.link).toBench, ⟨h.held.kept, h.held.writes⟩⟩, gap⟩

/-- A nested wire writer keeps the known words above its spill area. -/
theorem nest (h : Stand p H L S [(S.b, 8)] link first l cost msg m)
    (lined : S.b.toNat % 8 = 0) (gap : DisjointRead S.b 8 S.d 120)
    (w : Wrote p H S j more out u t) (mem : u.mem = m)
    (avoid : Avoid l [(8, j)] L.top) (fits : 8 + j ≤ L.frame) :
    Stand p H L S [(S.b, 8)] link first l (cost + more) out t.mem := by
  have next := (h.desk lined gap).nest w mem fits
  refine ⟨next.toBench, ⟨next.frame, .refl, fun q one => ?_, h.held.kept.inside⟩, fun _ _ => rfl⟩
  refine (h.bench.slot (mem ▸ w.effect) (h.held.kept.inside q one) fun r mem' => ?_).trans
    (h.held.kept.holds q one)
  simp only [Spot.marks, List.mem_cons, List.not_mem_nil, or_false] at mem'
  rcases mem' with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl (.head _))
  have away := (avoid q one).2 _ (.head _)
  exact .inr (.inr ⟨8, rfl, away.2, away.1⟩)

/-- The routine gives the buffer back. -/
theorem restore (h : Stand p H L S [] link first l cost msg m) (grant : Granted p H b 8 first m)
    (gap : DisjointRead b 8 S.d 120)
    (k : Stand p H L (S.take b) [(b, 8)] link m l' more out m')
    (gift : GoGift p writerAssert H S.sp b 8 [] 0 m' heap) :
    Stand p H L S [] link first l' (cost + more) out heap := by
  have mine := k.bench.extra _ (.head _)
  have none : ∀ x, S.I x → Outside [] x := fun _ _ r no => absurd no List.not_mem_nil
  have spare {a : Word} {n : Nat} : Clear [] a n := fun r no => absurd no List.not_mem_nil
  have frame := k.bench.frame.given gift mine mine.apart none
  have kept {off w : Nat} (fits : off + w ≤ L.top) :
      readLE heap (S.sp + word off) w = readLE m' (S.sp + word off) w :=
    gift.read (k.bench.frame.slot fits) (mine.frame k.bench.frame fits).flip spare
  have link' := kept (off := 0) (w := 8) (by unfold Layout.top; omega)
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at link'
  have own : GoEffect p writerAssert H S.sp
      ((b, 8) :: (S.d, 120) :: ([] ++ zone S.sp L.frame L.args)) more m m' :=
    k.bench.effect.mono fun r mem => ⟨r, by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .tail _ (.head _)
      rcases List.mem_append.mp mem with one | mem
      · exact List.mem_singleton.mp one ▸ .head _
      exact .tail _ (.tail _ mem), .refl r⟩
  have sink := k.bench.sink
  refine ⟨⟨⟨frame, gift.tables _ k.bench.table, ⟨{ sink.toGoOwned with
    safe := ⟨sink.safe.1, fun i hi => ⟨gift.live _ (sink.safe.2 i hi).live (gap i hi),
      (sink.safe.2 i hi).user, (sink.safe.2 i hi).high⟩⟩ }, sink.aligned, ?_⟩⟩, nofun, ?_,
    link'.trans k.bench.link⟩, ⟨frame, .refl, fun q mem => ?_, k.held.kept.inside⟩,
    fun _ _ => rfl⟩
  · exact GoSink.stream_same sink.stream fun i hi =>
      gift.kept _ (sink.safe.2 i hi) (gap i hi) fun r no => absurd no List.not_mem_nil
  · exact (h.bench.effect.absorb grant.2.2.2.1 own).release grant.2.2.2.1
      (gift.mono fun r no => absurd no List.not_mem_nil)
  exact (kept (k.held.kept.inside q mem)).trans (k.held.kept.holds q mem)

end Stand

end BtcLean.Impl.ISA.RV64.Wire
