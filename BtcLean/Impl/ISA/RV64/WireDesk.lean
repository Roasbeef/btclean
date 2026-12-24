import BtcLean.Impl.ISA.RV64.ShaWrites
import BtcLean.Impl.ISA.RV64.WireWrote

/-!
  # Inside a wire writer on RV64

  A wire writer runs a few instructions, calls another writer and goes on. This
  module follows one frame from the prologue to the return.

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
    (first : Memory) (cost : Nat) (msg : List UInt8) (m : Memory) : Prop where
  /-- The writer's facts. -/
  pen : Pen p H S (k + 8 + n) msg m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H S.sp ((S.d, 120) :: (S.b, 8) :: zone S.sp k n) cost first m
  /-- The saved return link. -/
  link : readLE m S.sp 8 = link

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {k n j cost more : Nat}
  {link : Word} {first m heap : Memory} {msg out input : List UInt8} {s t u : State}
  {post : State → Prop}

private theorem zone_mine {r : Word × Nat} (mem : r ∈ (S.d, 120) :: (S.b, 8) :: zone S.sp k n) :
    S.Mine (k + 8 + n) r := by
  simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨0, (BitVec.add_zero _).symm, by dsimp only; omega⟩)
  exact .inr (.inr ⟨k + 8, rfl, by dsimp only; omega⟩)

/-- One store to a slot of the frame or of the spill area. -/
theorem spill {sp : Word} (o : Word) (w : Nat)
    (ok : o.toNat + w ≤ k ∨ k + 8 ≤ o.toNat ∧ o.toNat + w ≤ k + 8 + n) (v : Word)
    (h : Changes (zone sp k n) m heap) : Changes (zone sp k n) m (storeLE w heap (sp + o) v) := by
  refine h.trans ?_
  have eq : BitVec.ofNat 64 o.toNat = o := by simp
  rcases ok with low | ⟨base, fits⟩
  · exact .store (off := o.toNat) (.head _) low (by rw [eq]) _ _
  refine .store (off := o.toNat - (k + 8)) (.tail _ (.head _)) (by omega) ?_ _ _
  rw [word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' base, eq]

private theorem own (h : Pen p H S (k + 8 + n) msg m) (writes : Changes (zone S.sp k n) m heap) :
    GoEffect p writerAssert H S.sp ((S.d, 120) :: (S.b, 8) :: zone S.sp k n) 0 m heap := by
  refine (GoEffect.changes (sp := S.sp) writes fun x mine r mem => ?_).mono fun r mem =>
    ⟨r, .tail _ (.tail _ mem), .refl r⟩
  have off := h.frame.held.records x mine
  simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact h.frame.held.off_base off (by change k ≤ k + 8 + n; omega)
  exact h.frame.held.off_high off (off := k + 8) (by change k + 8 + n ≤ k + 8 + n; omega)

/-- Stores to the frame leave the digest alone. -/
private theorem own_stream (h : Pen p H S (k + 8 + n) msg m)
    (writes : Changes (zone S.sp k n) m heap) : ShaStream.At heap S.d msg :=
  GoSink.stream_same h.sink.stream fun i hi => writes _ fun r mem => by
    have off := h.sink.off.2 i hi
    simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact h.frame.held.off_base off (by change k ≤ k + 8 + n; omega)
    exact h.frame.held.off_high off (off := k + 8) (by change k + 8 + n ≤ k + 8 + n; omega)

/-- The facts after the prologue. -/
theorem Desk.start (h : Pen p H S (k + 8 + n) msg first) (writes : Changes (zone S.sp k n) first m)
    (saved : readLE m S.sp 8 = link) : Desk p H S k n link first 0 msg m :=
  have e := own h writes
  ⟨h.after e (fun _ => zone_mine) (own_stream h writes), e, saved⟩

/-- Stores to the frame keep the facts. -/
theorem Desk.store (h : Desk p H S k n link first cost msg m)
    (writes : Changes (zone S.sp k n) m heap) (saved : readLE heap S.sp 8 = readLE m S.sp 8) :
    Desk p H S k n link first cost msg heap :=
  have e := own h.pen writes
  ⟨h.pen.after e (fun _ => zone_mine) (own_stream h.pen writes), h.effect.trans e,
    saved.trans h.link⟩

/-- Another writer may use the buffer. Stack slots keep their values. -/
theorem Pen.buffer {top off w : Nat} (h : Pen p H S top msg m) (writes : Framed m heap S.b 8)
    (fits : off + w ≤ top) : readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w :=
  writes _ _ (h.buf.frame h.frame fits).flip

/-- Stores to the buffer keep the facts. -/
theorem Desk.fill (h : Desk p H S k n link first cost msg m) (writes : Framed m heap S.b 8) :
    Desk p H S k n link first cost msg heap := by
  have e : GoEffect p writerAssert H S.sp ((S.d, 120) :: (S.b, 8) :: zone S.sp k n) 0 m heap :=
    h.pen.buf.own (.tail _ (.head _)) (.framed writes (List.mem_singleton_self _))
  refine ⟨h.pen.after e (fun _ => zone_mine) (h.pen.sink.stream.after writes h.pen.gap),
    h.effect.trans e, ?_⟩
  have eq := h.pen.buffer writes (off := 0) (w := 8) (by omega)
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at eq
  exact eq.trans h.link

/-- A stack slot keeps its value over a nested call that does not spill
there. -/
theorem Pen.slot {top : Nat} (h : Pen p H S top msg m)
    (e : GoEffect p writerAssert H S.sp (S.marks j) more m heap) {off w : Nat}
    (high : 8 + j ≤ off ∨ off + w ≤ 8) (fits : off + w ≤ top) (space : 8 + j ≤ top) :
    readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w := by
  refine e.read (h.frame.slot fits) fun r mem => ?_
  simp only [Spot.marks, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact (h.sink.frame h.frame fits).flip
  · exact (h.buf.frame h.frame fits).flip
  exact h.frame.clear (l := 8) (n := j) (by omega) fits space

/-- A nested call that appends to the message keeps the facts. -/
theorem Desk.sent (h : Desk p H S k n link first cost msg m)
    (e : GoEffect p writerAssert H S.sp (S.marks j) more m heap) (fits : 8 + j ≤ k)
    (stream : ShaStream.At heap S.d out) :
    Desk p H S k n link first (cost + more) out heap := by
  have mine : ∀ r ∈ S.marks j, S.Mine (k + 8 + n) r := fun r mem => by
    simp only [Spot.marks, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr ⟨8, rfl, by dsimp only; omega⟩)
  have wide : GoEffect p writerAssert H S.sp ((S.d, 120) :: (S.b, 8) :: zone S.sp k n) more
      m heap := e.mono fun r mem => by
    simp only [Spot.marks, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨_, .head _, .refl _⟩
    · exact ⟨_, .tail _ (.head _), .refl _⟩
    exact ⟨_, .tail _ (.tail _ (.head _)), 8, rfl, fits⟩
  refine ⟨h.pen.after e mine stream, h.effect.trans wide, ?_⟩
  have eq := h.pen.slot e (off := 0) (w := 8) (.inr le_rfl) (by omega) (by omega)
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at eq
  exact eq.trans h.link

/-- A nested wire writer appends its bytes. -/
theorem Desk.nest (h : Desk p H S k n link first cost msg m) (w : Wrote p H S j more out u t)
    (mem : u.mem = m) (fits : 8 + j ≤ k) : Desk p H S k n link first (cost + more) out t.mem :=
  h.sent (mem ▸ w.effect) fits w.stream

/-- A nested wire writer keeps a stack slot above its spill area. -/
theorem Desk.keep (h : Desk p H S k n link first cost msg m) (w : Wrote p H S j more out u t)
    (mem : u.mem = m) {off l : Nat} (high : 8 + j ≤ off) (fits : off + l ≤ k + 8 + n) :
    readLE t.mem (S.sp + word off) l = readLE m (S.sp + word off) l :=
  h.pen.slot (mem ▸ w.effect) (.inl high) fits (by omega)

/-- The saved link can be read. -/
theorem Desk.access (h : Desk p H S k n link first cost msg m) :
    DataAccess p.readable S.sp 8 := by
  have a := h.pen.frame.load (off := 0) (by change 0 + 8 ≤ k + 8 + n; omega) (by decide)
  rwa [show (S.area (k + 8 + n)).sp + word 0 = S.sp from BitVec.add_zero _] at a

/-- The whole frame with the spill area can be used. -/
theorem Desk.area (h : Desk p H S k n link first cost msg m) :
    Span p.writable S.sp (k + 8 + n) ∧ Span p.readable S.sp (k + 8 + n) ∧ S.sp.toNat % 8 = 0 := by
  have frame := h.pen.frame
  have w := frame.held.high (off := 0) (n := k + 8 + n) frame.held.write (Nat.zero_add _).le
  have r := frame.held.high (off := 0) (n := k + 8 + n) frame.held.read (Nat.zero_add _).le
  rw [show (S.area (k + 8 + n)).sp + word 0 = S.sp from BitVec.add_zero _] at w r
  exact ⟨w, r, frame.aligned⟩

/-- After the return the caller sees its own frame again. -/
theorem Desk.finish {top : Nat} {T : Spot} (whole : Pen p H T top input s.mem)
    (h : Desk p H (T.push k) k n (s.regs 1) s.mem cost msg t.mem) (deep : k ≤ T.depth)
    (back : t.pc = s.regs 1 ∧ t.regs 2 = T.sp ∧ t.regs 27 = T.g) (ok : t.regs 10 = 0) :
    Wrote p H T n cost msg s t := by
  refine ⟨back, ok, h.pen.sink.stream, whole.frame.lift deep h.effect fun r mem => ?_⟩
  simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact .inr ⟨_, .head _, .refl _⟩
  · exact .inr ⟨_, .tail _ (.head _), .refl _⟩
  · exact .inl (.refl _)
  refine .inr ⟨_, .tail _ (.tail _ (.head _)), 0, ?_, by dsimp only; omega⟩
  dsimp only
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← word, ← Spot.pop]
  exact (BitVec.add_zero _).symm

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
    Served p lib post u := by
  subst mem
  have enter := h.pen.frame.enter (d := e) (top := 40) deep (by change 40 ≤ k + 8 + n; omega)
  have sink := h.pen.sink.enter h.pen.frame (k := e) (top := 40) deep
    (by change 40 ≤ k + 8 + n; omega)
  have answers := calls.write S.I S.start msg input u
    ⟨pc, code.now h.pen.frame, even, by rw [stack, thread]; exact enter⟩
    (by rw [stack, digest]; exact sink) short len (by omega)
    (by
      rw [stack, ptr]
      exact source.enter h.pen.frame deep (by change 40 ≤ k + 8 + n; omega))
    (by rw [digest, ptr]; exact .single apart) (by rw [ptr, len]; exact bytes)
  refine .call answers.1 answers.2.1 fun t reply => ?_
  obtain ⟨⟨tpc, t2, t27⟩, stream, effect⟩ := answers.2.2 t reply
  obtain ⟨t11, t12⟩ := calls.silent u t pc reply
  rw [stack] at t2 effect
  rw [digest] at stream effect
  have wide : GoEffect p writerAssert H S.sp (S.marks 32) 0 u.mem t.mem :=
    effect.mono fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩
  exact next t tpc t2 (t27.trans thread) t11 t12 wide (h.sent wide space stream)

end BtcLean.Impl.ISA.RV64.Wire
