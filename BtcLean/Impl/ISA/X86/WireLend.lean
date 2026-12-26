import BtcLean.Impl.ISA.X86.GoGifts
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.WireBench

/-!
  # A buffer that a serializer takes and gives back on x86-64

  The routines around the wire writers get their buffers from the runtime.
  Their callers see only the object behind the writer change.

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

/-- The writer with the method table `tab` and the object `sink`, without other
objects. -/
abbrev bare (tab sink : Word) (kind : Sink := .digest) : Port := ⟨tab, sink, [], kind⟩

/-- The writer and a buffer of `n` bytes. -/
abbrev lent (tab sink b : Word) (n : Nat) (kind : Sink := .digest) : Port :=
  ⟨tab, sink, [(b, n)], kind⟩

end Port

namespace Bench

variable {p : Permissions} {H : GoHeap} {L : Layout} {tab sink b sp g : Word} {kind : Sink}
  {depth cost more n : Nat} {I : Word → Prop} {start first m m' heap : Memory} {l l' : Fields}
  {msg out : List UInt8}

/-- The routine takes an unused buffer. -/
theorem borrow (h : Bench p H L (.bare tab sink kind) sp g depth I start first l cost msg m)
    (new : New p H b n first m)
    (clear : ∀ r ∈ (Port.bare tab sink kind).parts m, DisjointRead b n r.1 r.2)
    (frame : GoFrame p H ⟨sp, depth, L.top⟩ g I start first) :
    Bench p H L (.lent tab sink b n kind) sp g depth I start m l 0 msg m where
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
  took := h.desk.sink.took

/-- What the routine changed with the buffer. -/
private theorem hides (h : Bench p H L (.bare tab sink kind) sp g depth I start first l cost msg m)
    (new : New p H b n first m)
    (k : Bench p H L (.lent tab sink b n kind) sp g depth I start m l' more out m') :
    GoEffect p writerAssert H sp ((Port.bare tab sink kind).area first L sp) (cost + more) first
      m' := by
  refine h.effect.renew k.effect fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · rcases h.took.fresh q mem with old | free
    · exact .inl ⟨q, List.mem_append_left _ old, .refl q⟩
    exact .inr free
  rcases List.mem_append.mp mem with mem | mem
  · obtain rfl := List.mem_singleton.mp mem
    exact .inr new.free
  exact .inl ⟨q, List.mem_append_right _ (List.mem_append_right _ mem), .refl q⟩

/-- The routine gives the buffer back. -/
theorem restore (h : Bench p H L (.bare tab sink kind) sp g depth I start first l cost msg m)
    (new : New p H b n first m) (past : (Port.bare tab sink kind).Past H first)
    (k : Bench p H L (.lent tab sink b n kind) sp g depth I start m l' more out m')
    (gift : GoGift p writerAssert H sp b n [] 0 m' heap) :
    Bench p H L (.bare tab sink kind) sp g depth I start first l' (cost + more) out heap := by
  have own := k.desk.objects _ (.head _)
  have ⟨holds, same⟩ := k.desk.sink.gifted gift (k.desk.clear _ (.head _)) past new.free
  refine ⟨k.kept.gifted (k := 0) (gift.mono fun _ mem => by cases mem) own
    (fun q mem => ⟨k.kept.inside q mem, fun r one => ?_⟩) (Nat.zero_le _),
    (hides h new k).release new.free (gift.mono fun _ mem => by cases mem),
    ⟨?_, holds, nofun, nofun⟩,
    (h.took.trans k.took h.effect.grown k.effect.grown : Port.Took _ _ _ _ _ _).stay holds same⟩
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨Nat.zero_le _, .inl (Nat.zero_le _)⟩
  cases kind
  · exact gift.tables _ k.desk.table
  exact k.desk.table

/-- The routine leaves a buffer that its caller does not know. -/
theorem abandon (h : Bench p H L (.bare tab sink kind) sp g depth I start first l cost msg m)
    (new : New p H b n first m)
    (k : Bench p H L (.lent tab sink b n kind) sp g depth I start m l' more out m') :
    Bench p H L (.bare tab sink kind) sp g depth I start first l' (cost + more) out m' where
  kept := k.kept
  effect := hides h new k
  desk := ⟨k.desk.table, k.desk.sink, nofun, nofun⟩
  took := h.took.trans k.took h.effect.grown k.effect.grown

end Bench

end BtcLean.Impl.ISA.X86.Wire
