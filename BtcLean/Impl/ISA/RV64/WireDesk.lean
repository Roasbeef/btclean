import BtcLean.Impl.ISA.RV64.WireBench
import BtcLean.Impl.ISA.RV64.WirePen
import BtcLean.Impl.ISA.RV64.WireWrote

/-!
  # Inside a wire writer on RV64

  A wire writer owns its buffer. This module follows its frame from the
  prologue to the return.

  Checked claims:
  * Stores to the frame, stores to the buffer and nested writers keep the
    facts of the frame.
  * A stack slot above the spill area of a nested call keeps its value.
  * After the return the caller sees a change only behind the writer, in the
    buffer and in the spill slots.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The facts inside a frame of `k` bytes with `n` spill bytes of the caller.
The first memory is the one at the entry. -/
structure Desk (p : Permissions) (H : GoHeap) (S : Spot) (k n : Nat) (link : Word)
    (first : Memory) (cost : Nat) (msg : List UInt8) (m : Memory) : Prop
    extends Bench p H S k n [(S.b, 8)] link first cost msg m where
  /-- The buffer is aligned. -/
  lined : S.b.toNat % 8 = 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {k n j cost more : Nat}
  {link : Word} {first m heap : Memory} {msg out input : List UInt8} {s t u : State}
  {post : State → Prop}

/-- The writer's facts. -/
theorem Desk.pen (h : Desk p H S k n link first cost msg m) : Pen p H S (k + 8 + n) msg m :=
  ⟨h.toLine, h.extra _ (.head _), h.lined, h.clear _ (.head _)⟩

/-- The facts after the prologue. -/
theorem Desk.start (h : Pen p H S (k + 8 + n) msg first) (writes : Changes (zone S.sp k n) first m)
    (saved : readLE m S.sp 8 = link) : Desk p H S k n link first 0 msg m :=
  ⟨.start h.toLine (List.forall_mem_singleton.mpr h.buf) (List.forall_mem_singleton.mpr h.gap)
    writes saved, h.lined⟩

/-- Stores to the frame keep the facts. -/
theorem Desk.store (h : Desk p H S k n link first cost msg m)
    (writes : Changes (zone S.sp k n) m heap) (saved : readLE heap S.sp 8 = readLE m S.sp 8) :
    Desk p H S k n link first cost msg heap := ⟨h.toBench.store writes saved, h.lined⟩

/-- Another writer may use the buffer. Stack slots keep their values. -/
theorem Pen.buffer {top off w : Nat} (h : Pen p H S top msg m) (writes : Framed m heap S.b 8)
    (fits : off + w ≤ top) : readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w :=
  writes _ _ (h.buf.frame h.frame fits).flip

private theorem marks_inside (fits : 8 + j ≤ k) :
    ∀ r ∈ S.marks m j, r ∈ S.port.parts m ∨ r ∈ [(S.b, 8)] ∨ S.Local k r := fun r mem => by
  simp only [Spot.marks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
  rcases mem with part | rfl | rfl
  · exact .inl part
  · exact .inr (.inl (.head _))
  exact .inr (.inr ⟨8, rfl, le_rfl, fits⟩)

/-- Stores to the buffer keep the facts. -/
theorem Desk.fill (h : Desk p H S k n link first cost msg m) (writes : Framed m heap S.b 8) :
    Desk p H S k n link first cost msg heap := ⟨h.toBench.fill (.head _) writes, h.lined⟩

/-- A nested call that appends to the message keeps the facts. -/
theorem Desk.sent (h : Desk p H S k n link first cost msg m)
    (e : GoEffect p writerAssert H S.sp (S.marks m j) more m heap) (fits : 8 + j ≤ k)
    (took : S.port.Took p H out m heap) :
    Desk p H S k n link first (cost + more) out heap :=
  ⟨h.toBench.step e (marks_inside fits) took, h.lined⟩

/-- A stack slot keeps its value over a nested call that spills below it. -/
theorem Desk.hold (h : Desk p H S k n link first cost msg m)
    (e : GoEffect p writerAssert H S.sp (S.marks m j) more m heap) {off w : Nat}
    (high : 8 + j ≤ off) (fits : off + w ≤ k + 8 + n) :
    readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w :=
  h.toBench.slot e fits fun r mem => by
    simp only [Spot.marks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
    rcases mem with part | rfl | rfl
    · exact .inl part
    · exact .inr (.inl (.head _))
    exact .inr (.inr ⟨8, rfl, .inl high, by dsimp only; omega⟩)

/-- A nested wire writer appends its bytes. -/
theorem Desk.nest (h : Desk p H S k n link first cost msg m) (w : Wrote p H S j more out u t)
    (mem : u.mem = m) (fits : 8 + j ≤ k) : Desk p H S k n link first (cost + more) out t.mem := by
  subst mem
  exact h.sent w.effect fits w.took

/-- A nested wire writer keeps a stack slot above its spill area. -/
theorem Desk.keep (h : Desk p H S k n link first cost msg m) (w : Wrote p H S j more out u t)
    (mem : u.mem = m) {off l : Nat} (high : 8 + j ≤ off) (fits : off + l ≤ k + 8 + n) :
    readLE t.mem (S.sp + word off) l = readLE m (S.sp + word off) l := by
  subst mem
  exact h.hold w.effect high fits

/-- The heap still has room. -/
theorem Desk.room (h : Desk p H S k n link first cost msg m)
    (enough : cost + more ≤ H.room first) : more ≤ H.room m := h.toBench.room enough

/-- After the return the caller sees its own frame again. -/
theorem Desk.finish {top : Nat} {T : Spot} (whole : Pen p H T top input s.mem)
    (h : Desk p H (T.push k) k n (s.regs 1) s.mem cost msg t.mem) (deep : k ≤ T.depth)
    (back : t.pc = s.regs 1 ∧ t.regs 2 = T.sp ∧ t.regs 27 = T.g) (ok : t.regs 10 = 0) :
    Wrote p H T n cost msg s t :=
  ⟨back, ok, h.took, (lift_zone (n := n) whole.frame h.effect deep).mono fun r mem => by
    have mem : r ∈ T.port.parts s.mem ++ [(T.b, 8)] ++ [(T.sp + 8, n)] := mem
    exact ⟨r, by rwa [List.append_assoc] at mem, .refl r⟩⟩

/-- The writer calls the Write method on a slice. -/
theorem Desk.write (h : Desk p H S k n link first cost msg m) {e cap : Nat} {src : Word}
    (serves : S.Serves p lib H e) (deep : e ≤ S.depth) (space : 40 ≤ k)
    (pc : u.pc = S.entry) (even : u.regs 1 &&& ~~~1 = u.regs 1)
    (stack : u.regs 2 = S.sp) (thread : u.regs 27 = S.g) (object : u.regs 10 = S.d)
    (ptr : u.regs 11 = src) (len : u.regs 12 = word input.length)
    (room : (u.regs 13).toNat = cap) (enough : input.length ≤ cap) (mem : u.mem = m)
    (source : Source p H (S.area (k + 8 + n)) m src input.length)
    (apart : Clear (S.port.parts m) src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (short : S.kind.Fits (msg.length + input.length)) (cash : cost + S.kind.fee ≤ H.room first)
    (next : ∀ t, t.pc = u.regs 1 → t.regs 2 = S.sp → t.regs 27 = S.g → t.regs 11 = 0 →
      GoEffect p writerAssert H S.sp (S.marks m 32) S.kind.fee m t.mem →
      Desk p H S k n link first (cost + S.kind.fee) (msg ++ input) t.mem → Served p lib post t)
    (legal : cap < 2 ^ 63 := by decide) : Served p lib post u :=
  h.toBench.write serves deep space pc even stack thread object ptr len room enough legal mem source
    apart bytes short cash fun t tpc t2 t27 t11 effect bench =>
      next t tpc t2 t27 t11
        (effect.mono fun r mem => by
          rcases List.mem_append.mp mem with part | mem
          · exact ⟨r, List.mem_append_left _ part, .refl r⟩
          obtain rfl := List.mem_singleton.mp mem
          exact ⟨_, List.mem_append_right _ (.tail _ (.head _)), .refl _⟩)
        ⟨bench, h.lined⟩

end BtcLean.Impl.ISA.RV64.Wire
