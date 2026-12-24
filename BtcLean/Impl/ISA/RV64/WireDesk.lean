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
  * After the return the caller sees a change only in the digest, the buffer
    and the spill slots.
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
  /-- The buffer does not meet the digest. -/
  gap : DisjointRead S.b 8 S.d 120

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {k n j cost more : Nat}
  {link : Word} {first m heap : Memory} {msg out input : List UInt8} {s t u : State}
  {post : State → Prop}

/-- The writer's facts. -/
theorem Desk.pen (h : Desk p H S k n link first cost msg m) : Pen p H S (k + 8 + n) msg m :=
  ⟨h.toLine, h.extra _ (.head _), h.lined, h.gap⟩

/-- The facts after the prologue. -/
theorem Desk.start (h : Pen p H S (k + 8 + n) msg first) (writes : Changes (zone S.sp k n) first m)
    (saved : readLE m S.sp 8 = link) : Desk p H S k n link first 0 msg m :=
  ⟨.start h.toLine (fun o one => by obtain rfl := List.mem_singleton.mp one; exact h.buf) writes
    saved, h.lined, h.gap⟩

/-- Stores to the frame keep the facts. -/
theorem Desk.store (h : Desk p H S k n link first cost msg m)
    (writes : Changes (zone S.sp k n) m heap) (saved : readLE heap S.sp 8 = readLE m S.sp 8) :
    Desk p H S k n link first cost msg heap :=
  ⟨h.toBench.store writes saved, h.lined, h.gap⟩

/-- Another writer may use the buffer. Stack slots keep their values. -/
theorem Pen.buffer {top off w : Nat} (h : Pen p H S top msg m) (writes : Framed m heap S.b 8)
    (fits : off + w ≤ top) : readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w :=
  writes _ _ (h.buf.frame h.frame fits).flip

private theorem marks_inside (fits : 8 + j ≤ k) :
    ∀ r ∈ S.marks j, r = (S.d, 120) ∨ r ∈ [(S.b, 8)] ∨ S.Local k r := fun r mem => by
  simp only [Spot.marks, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl (.head _))
  exact .inr (.inr ⟨8, rfl, le_rfl, fits⟩)

/-- Stores to the buffer keep the facts. -/
theorem Desk.fill (h : Desk p H S k n link first cost msg m) (writes : Framed m heap S.b 8) :
    Desk p H S k n link first cost msg heap :=
  ⟨h.toBench.fill (.head _) h.gap writes, h.lined, h.gap⟩

/-- A nested call that appends to the message keeps the facts. -/
theorem Desk.sent (h : Desk p H S k n link first cost msg m)
    (e : GoEffect p writerAssert H S.sp (S.marks j) more m heap) (fits : 8 + j ≤ k)
    (stream : ShaStream.At heap S.d out) :
    Desk p H S k n link first (cost + more) out heap :=
  ⟨h.toBench.step e (marks_inside fits) stream, h.lined, h.gap⟩

/-- A stack slot keeps its value over a nested call that spills below it. -/
theorem Desk.hold (h : Desk p H S k n link first cost msg m)
    (e : GoEffect p writerAssert H S.sp (S.marks j) more m heap) {off w : Nat}
    (high : 8 + j ≤ off) (fits : off + w ≤ k + 8 + n) :
    readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w :=
  h.toBench.slot e fits fun r mem => by
    simp only [Spot.marks, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl (.head _))
    exact .inr (.inr ⟨8, rfl, .inl high, by dsimp only; omega⟩)

/-- A nested wire writer appends its bytes. -/
theorem Desk.nest (h : Desk p H S k n link first cost msg m) (w : Wrote p H S j more out u t)
    (mem : u.mem = m) (fits : 8 + j ≤ k) : Desk p H S k n link first (cost + more) out t.mem :=
  h.sent (mem ▸ w.effect) fits w.stream

/-- A nested wire writer keeps a stack slot above its spill area. -/
theorem Desk.keep (h : Desk p H S k n link first cost msg m) (w : Wrote p H S j more out u t)
    (mem : u.mem = m) {off l : Nat} (high : 8 + j ≤ off) (fits : off + l ≤ k + 8 + n) :
    readLE t.mem (S.sp + word off) l = readLE m (S.sp + word off) l :=
  h.hold (mem ▸ w.effect) high fits

/-- After the return the caller sees its own frame again. -/
theorem Desk.finish {top : Nat} {T : Spot} (whole : Pen p H T top input s.mem)
    (h : Desk p H (T.push k) k n (s.regs 1) s.mem cost msg t.mem) (deep : k ≤ T.depth)
    (back : t.pc = s.regs 1 ∧ t.regs 2 = T.sp ∧ t.regs 27 = T.g) (ok : t.regs 10 = 0) :
    Wrote p H T n cost msg s t :=
  ⟨back, ok, h.sink.stream, lift_zone whole.frame h.effect deep⟩

/-- The writer calls the digest's Write method on a slice. -/
theorem Desk.write (h : Desk p H S k n link first cost msg m) {e fee cap : Nat} {src : Word}
    (calls : ShaWrites p lib H e fee) (deep : e ≤ S.depth) (space : 40 ≤ k)
    (code : Linked p S.I S.start (btcdRV64ShaWriteBase, btcdRV64ShaWrite))
    (pc : u.pc = btcdRV64ShaWriteBase) (even : u.regs 1 &&& ~~~1 = u.regs 1)
    (stack : u.regs 2 = S.sp) (thread : u.regs 27 = S.g) (digest : u.regs 10 = S.d)
    (ptr : u.regs 11 = src) (len : u.regs 12 = word input.length)
    (room : (u.regs 13).toNat = cap) (enough : input.length ≤ cap) (mem : u.mem = m)
    (source : Source p H (S.area (k + 8 + n)) m src input.length)
    (apart : DisjointRead S.d 120 src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (short : msg.length + input.length < 2 ^ 61)
    (next : ∀ t, t.pc = u.regs 1 → t.regs 2 = S.sp → t.regs 27 = S.g → t.regs 11 = 0 →
      t.regs 12 = 0 → GoEffect p writerAssert H S.sp (S.marks 32) 0 m t.mem →
      Desk p H S k n link first cost (msg ++ input) t.mem → Served p lib post t) :
    Served p lib post u :=
  h.toBench.write calls deep space code pc even stack thread digest ptr len room enough mem source
    apart bytes short fun t tpc t2 t27 t11 t12 effect bench =>
      next t tpc t2 t27 t11 t12
        (effect.mono fun r mem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl
          · exact ⟨_, .head _, .refl _⟩
          exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩)
        ⟨bench, h.lined, h.gap⟩

end BtcLean.Impl.ISA.RV64.Wire
