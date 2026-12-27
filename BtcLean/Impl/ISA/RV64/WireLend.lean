import BtcLean.Impl.ISA.RV64.WireStand

/-!
  # A routine that takes a slice from the allocator on RV64

  binary.Write asks the allocator for a small slice and passes it to the writer.
  The slice is not given back. It stays with the garbage collector, and the
  caller does not see it.

  Checked claims:
  * The routine owns the slice, apart from the ranges behind the writer.
  * A call of the Write method keeps the known words of the frame.
  * At the end only the ranges behind the writer and the frame have changed,
    apart from fresh memory.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {S : Spot}
  {os : List (Word × Nat)} {link b ret : Word} {first m m' : Memory} {l l' : Fields}
  {cost more k n w d cap : Nat} {msg out input : List UInt8} {u : State} {post : State → Prop}

/-- The changes to an object that was fresh at the entry are not visible to the
caller. -/
theorem Bench.abandon (h : Bench p H S k n [] link first cost msg m)
    (grant : Granted p H b w first m) (u : Bench p H S k n [(b, w)] link m more out m') :
    Bench p H S k n [] link first (cost + more) out m' := by
  refine ⟨u.toLine, nofun, nofun, h.effect.renew u.effect fun q mem => ?_,
    h.took.trans u.took h.effect.grown u.effect.grown, u.link⟩
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with part | one
    · rcases h.took.fresh q part with old | free
      · exact .inl ⟨q, List.mem_append_left _ (List.mem_append_left _ old), .refl q⟩
      exact .inr free
    obtain rfl := List.mem_singleton.mp one
    exact .inr grant.2.2.2.1
  exact .inl ⟨q, List.mem_append_right _ mem, .refl q⟩

namespace Stand

/-- The routine owns a slice that was unused at the entry. -/
theorem lend (h : Stand p H L S [] link first l cost msg m) (grant : Granted p H b w first m)
    (base : Line p H S (L.frame + 8 + L.args) msg first)
    (same : S.port.parts m = S.port.parts first) :
    Stand p H L S [(b, w)] link m l 0 msg m where
  bench := .start h.bench.toLine
    (List.forall_mem_singleton.mpr
      (.fresh base.frame grant.2.1 grant.2.2.1 grant.2.2.2.1 grant.2.2.2.2))
    (List.forall_mem_singleton.mpr fun r mem => by
      rw [same] at mem
      exact (base.sink.owned r mem).miss grant.2.2.2.1)
    (fun _ _ => rfl) h.bench.link
  held := ⟨h.held.kept, h.held.writes⟩

/-- The routine leaves the slice to the garbage collector. -/
theorem abandon (h : Stand p H L S [] link first l cost msg m) (grant : Granted p H b w first m)
    (k : Stand p H L S [(b, w)] link m l' more out m') :
    Stand p H L S [] link first l' (cost + more) out m' :=
  ⟨h.bench.abandon grant k.bench, k.held⟩

/-- A call of the Write method with a slice. -/
theorem write {src : Word} (h : Stand p H L S os link first l cost msg m)
    (serves : S.Serves p lib H d) (at_ : Enters S.entry ret S.sp S.g m u)
    (even : ret &&& ~~~1 = ret) (deep : d ≤ S.depth) (object : u.regs 10 = S.d)
    (ptr : u.regs 11 = src) (len : u.regs 12 = word input.length) (room : (u.regs 13).toNat = cap)
    (enough : input.length ≤ cap)
    (source : Source p H (S.area (L.frame + 8 + L.args)) m src input.length)
    (apart : Clear (S.port.parts m) src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (short : S.kind.Fits (msg.length + input.length)) (cash : cost + S.kind.fee ≤ H.room first)
    (avoid : Avoid l [(8, 32)] L.top) (fits : 40 ≤ L.frame)
    (next : ∀ t, Runs ret S.sp S.g t → t.regs 11 = 0 →
      Stand p H L S os link first l (cost + S.kind.fee) (msg ++ input) t.mem →
      Served p lib post t) (legal : cap < 2 ^ 63 := by decide) : Served p lib post u := by
  refine h.bench.write serves deep fits at_.run.pc (by rw [at_.link]; exact even) at_.run.stack
    at_.run.thread object ptr len room enough legal at_.mem source apart bytes short cash
    fun t pc sp g ok effect bench => ?_
  refine next t ⟨pc.trans at_.link, sp, g⟩ ok ⟨bench, ⟨bench.frame, .refl, fun q one => ?_,
    h.held.kept.inside⟩, fun _ _ => rfl⟩
  have away := (avoid q one).2 _ (.head _)
  refine (h.bench.slot effect (h.held.kept.inside q one) fun r mem => ?_).trans
    (h.held.kept.holds q one)
  rcases List.mem_append.mp mem with part | mem
  · exact .inl part
  obtain rfl := List.mem_singleton.mp mem
  exact .inr (.inr ⟨8, rfl, away.2, away.1⟩)

end Stand

end BtcLean.Impl.ISA.RV64.Wire
