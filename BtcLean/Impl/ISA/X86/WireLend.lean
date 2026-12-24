import BtcLean.Impl.ISA.X86.GoGifts
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.WireBench

/-!
  # A buffer that a serializer takes and gives back on x86-64

  The routines around the wire writers get their buffers from the runtime.
  Their callers see only the digest change.

  Checked claims:
  * An unused buffer becomes an object of the routine.
  * After the routine gave it back, no trace of the buffer is left. The same
    holds if the routine drops a new buffer.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace Port

/-- The digest behind the method table `tab`, without other objects. -/
abbrev bare (tab digest : Word) : Port := ⟨tab, digest, []⟩

/-- The digest and a buffer of `n` bytes. -/
abbrev lent (tab digest b : Word) (n : Nat) : Port := ⟨tab, digest, [(b, n)]⟩

end Port

namespace Bench

variable {p : Permissions} {H : GoHeap} {L : Layout} {tab digest b sp g : Word}
  {depth cost more n : Nat} {I : Word → Prop} {start first m m' heap : Memory} {l l' : Fields}
  {msg out : List UInt8}

/-- The routine takes an unused buffer. -/
theorem borrow (h : Bench p H L (.bare tab digest) sp g depth I start first l cost msg m)
    (new : New p H b n first m) (clear : DisjointRead b n digest 120)
    (frame : GoFrame p H ⟨sp, depth, L.top⟩ g I start first) :
    Bench p H L (.lent tab digest b n) sp g depth I start m l 0 msg m where
  kept := h.kept
  effect := .refl
  desk := {
    table := h.desk.table
    sink := h.desk.sink
    objects := fun o one => by
      obtain rfl := List.mem_singleton.mp one
      exact new.owned frame
    clear := fun o one => by
      obtain rfl := List.mem_singleton.mp one
      exact clear }

/-- The routine gives the buffer back. -/
theorem restore (h : Bench p H L (.bare tab digest) sp g depth I start first l cost msg m)
    (new : New p H b n first m)
    (k : Bench p H L (.lent tab digest b n) sp g depth I start m l' more out m')
    (gift : GoGift p writerAssert H sp b n [] 0 m' heap) :
    Bench p H L (.bare tab digest) sp g depth I start first l' (cost + more) out heap := by
  have own := k.desk.objects _ (.head _)
  have clear := k.desk.clear _ (.head _)
  have sink := k.desk.sink
  refine ⟨k.kept.gifted (k := 0) (gift.mono fun _ mem => by cases mem) own
    (fun q mem => ⟨k.kept.inside q mem, fun r one => ?_⟩) (Nat.zero_le _), ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨Nat.zero_le _, .inl (Nat.zero_le _)⟩
  · refine (h.effect.absorb new.free (k.effect.mono fun r mem => ⟨r, ?_, .refl r⟩)).release
      new.free (gift.mono fun _ mem => by cases mem)
    simp only [Port.area, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      false_or] at mem ⊢
    tauto
  refine ⟨gift.tables _ k.desk.table, ⟨{ sink.toGoOwned with safe := ⟨sink.safe.1, fun i hi =>
    ⟨gift.live _ (sink.safe.2 i hi).live (clear i hi), (sink.safe.2 i hi).user,
      (sink.safe.2 i hi).high⟩⟩ }, sink.aligned, ?_⟩, nofun, nofun⟩
  exact GoSink.stream_same sink.stream fun i hi =>
    gift.kept _ (sink.safe.2 i hi) (clear i hi) fun _ mem => by cases mem

/-- The routine leaves a buffer that its caller does not know. -/
theorem abandon (h : Bench p H L (.bare tab digest) sp g depth I start first l cost msg m)
    (new : New p H b n first m)
    (k : Bench p H L (.lent tab digest b n) sp g depth I start m l' more out m') :
    Bench p H L (.bare tab digest) sp g depth I start first l' (cost + more) out m' where
  kept := k.kept
  effect := h.effect.absorb new.free (k.effect.mono fun r mem => ⟨r, by
    simp only [Port.area, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      false_or] at mem ⊢
    tauto, .refl r⟩)
  desk := ⟨k.desk.table, k.desk.sink, nofun, nofun⟩

end Bench

end BtcLean.Impl.ISA.X86.Wire
