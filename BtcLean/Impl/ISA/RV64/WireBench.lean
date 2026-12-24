import BtcLean.Impl.ISA.RV64.ShaWrites
import BtcLean.Impl.ISA.RV64.WireLine

/-!
  # Inside a serializer routine on RV64

  A routine runs a few instructions, calls another function and goes on. This
  module follows one frame from the prologue to the return. The routine may
  own some objects in addition to the digest, such as a buffer.

  Checked claims:
  * Stores to the frame, stores to an owned object and calls keep the facts of
    the frame.
  * A stack slot keeps its value over every call that does not spill there.
  * After the return the caller sees a change only in the digest, the owned
    objects and the spill slots.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The facts inside a frame of `k` bytes with `n` spill bytes of the caller.
The first memory is the one at the entry. The routine owns the objects `os`. -/
structure Bench (p : Permissions) (H : GoHeap) (S : Spot) (k n : Nat) (os : List (Word × Nat))
    (link : Word) (first : Memory) (cost : Nat) (msg : List UInt8) (m : Memory) : Prop
    extends Line p H S (k + 8 + n) msg m where
  /-- The owned objects. -/
  extra : ∀ o ∈ os, GoOwned p H (S.area (k + 8 + n)) S.I o.1 o.2 m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H S.sp ((S.d, 120) :: (os ++ zone S.sp k n)) cost first m
  /-- The saved return link. -/
  link : readLE m S.sp 8 = link

/-- A part of the frame above the saved link. -/
def Spot.Local (S : Spot) (k : Nat) (r : Word × Nat) : Prop :=
  ∃ l, r.1 = S.sp + word l ∧ 8 ≤ l ∧ l + r.2 ≤ k

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {k n j cost more : Nat}
  {link : Word} {first m heap : Memory} {msg out input : List UInt8} {s t u : State}
  {os rs : List (Word × Nat)} {post : State → Prop}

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

/-- A slot above the frame is not in the frame. -/
theorem above {sp : Word} {k off w : Nat} (writes : Framed m heap sp k) (high : k ≤ off)
    (fits : off + w ≤ 2 ^ 64) : readLE heap (sp + word off) w = readLE m (sp + word off) w := by
  refine writes _ _ fun i hi => ?_
  have eq : sp + word off + BitVec.ofNat 64 i - sp = word (off + i) := by
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, word, word, BitVec.ofNat_add]
  rw [eq, word, BitVec.toNat_ofNat]
  omega

private theorem own (h : Line p H S (k + 8 + n) msg m) (writes : Changes (zone S.sp k n) m heap) :
    GoEffect p writerAssert H S.sp (zone S.sp k n) 0 m heap :=
  .changes writes fun x mine r mem => by
    have off := h.frame.held.records x mine
    simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact h.frame.held.off_base off (by change k ≤ k + 8 + n; omega)
    exact h.frame.held.off_high off (off := k + 8) (by change k + 8 + n ≤ k + 8 + n; omega)

private theorem own_spare (h : Line p H S (k + 8 + n) msg m) {o : Word} {l : Nat}
    (object : GoOwned p H (S.area (k + 8 + n)) S.I o l m) : Clear (zone S.sp k n) o l :=
  fun r mem i hi => by
    have off := object.off.2 i hi
    simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact h.frame.held.off_base off (by change k ≤ k + 8 + n; omega)
    exact h.frame.held.off_high off (off := k + 8) (by change k + 8 + n ≤ k + 8 + n; omega)

private theorem zone_apart (h : Line p H S (k + 8 + n) msg m) :
    ∀ r ∈ zone S.sp k n, ∀ x, S.I x → r.2 ≤ (x - r.1).toNat := fun r mem x one => by
  have off := h.frame.off x one
  simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact h.frame.held.off_base off (by change k ≤ k + 8 + n; omega)
  exact h.frame.held.off_high off (off := k + 8) (by change k + 8 + n ≤ k + 8 + n; omega)

/-- The facts after stores to the frame. -/
theorem Line.stores (h : Line p H S (k + 8 + n) msg m) (writes : Changes (zone S.sp k n) m heap) :
    Line p H S (k + 8 + n) msg heap ∧ GoEffect p writerAssert H S.sp (zone S.sp k n) 0 m heap :=
  have e := own h writes
  ⟨h.after e (zone_apart h) (h.sink.after e (own_spare h h.sink.toGoOwned)).stream, e⟩

/-- The frame of a callee lies below the slots of its caller. -/
theorem Line.far {top off w : Nat} (h : Line p H S top msg m) (low : j ≤ k + off)
    (deep : k ≤ S.depth) (fits : off + w ≤ top) :
    DisjointRead (S.push k).sp j (S.sp + word off) w := by
  have whole := h.frame.held.write.1
  have base := h.frame.held.deep
  change (S.sp - word S.depth).toNat + (S.depth + top) ≤ 2 ^ 64 at whole
  change H.floor + S.depth ≤ S.sp.toNat at base
  rw [StackArea.below_nat (by omega)] at whole
  intro i hi
  have eq : S.sp + word off + BitVec.ofNat 64 i - (S.push k).sp = word (k + (off + i)) := by
    rw [S.pop k, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (S.push k).sp,
      BitVec.add_sub_cancel, word, word, word, BitVec.ofNat_add, BitVec.ofNat_add]
  rw [eq, word, BitVec.toNat_ofNat]
  omega

/-- The facts after the prologue. -/
theorem Bench.start (h : Line p H S (k + 8 + n) msg first)
    (extra : ∀ o ∈ os, GoOwned p H (S.area (k + 8 + n)) S.I o.1 o.2 first)
    (writes : Changes (zone S.sp k n) first m) (saved : readLE m S.sp 8 = link) :
    Bench p H S k n os link first 0 msg m :=
  have ⟨line, e⟩ := h.stores writes
  ⟨line, fun o one => (extra o one).after e.grown,
    e.mono fun r mem => ⟨r, .tail _ (List.mem_append_right _ mem), .refl r⟩, saved⟩

/-- Stores to the frame keep the facts. -/
theorem Bench.store (h : Bench p H S k n os link first cost msg m)
    (writes : Changes (zone S.sp k n) m heap) (saved : readLE heap S.sp 8 = readLE m S.sp 8) :
    Bench p H S k n os link first cost msg heap :=
  have ⟨line, e⟩ := h.stores writes
  ⟨line, fun o one => (h.extra o one).after e.grown,
    h.effect.trans (e.mono fun r mem => ⟨r, .tail _ (List.mem_append_right _ mem), .refl r⟩),
    saved.trans h.link⟩

/-- A stack slot does not meet an owned object. -/
theorem Bench.object (h : Bench p H S k n os link first cost msg m) {o : Word × Nat}
    (one : o ∈ os) {off w : Nat} (fits : off + w ≤ k + 8 + n) :
    DisjointRead (S.sp + word off) w o.1 o.2 := (h.extra o one).frame h.frame fits

/-- A stack slot keeps its value over a call that does not spill there. -/
theorem Bench.slot (h : Bench p H S k n os link first cost msg m)
    (e : GoEffect p writerAssert H S.sp rs more m heap) {off w : Nat} (fits : off + w ≤ k + 8 + n)
    (away : ∀ r ∈ rs, r = (S.d, 120) ∨ r ∈ os ∨
      ∃ l, r.1 = S.sp + word l ∧ (l + r.2 ≤ off ∨ off + w ≤ l) ∧ l + r.2 ≤ k + 8 + n) :
    readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w := by
  refine e.read (h.frame.slot fits) fun r mem => ?_
  rcases away r mem with rfl | one | ⟨l, base, gap, inner⟩
  · exact (h.sink.frame h.frame fits).flip
  · exact (h.object one fits).flip
  rw [base]
  exact h.frame.clear gap fits inner

/-- A call that writes the digest, the owned objects and spill slots keeps the
facts. -/
theorem Bench.step (h : Bench p H S k n os link first cost msg m)
    (e : GoEffect p writerAssert H S.sp rs more m heap)
    (inside : ∀ r ∈ rs, r = (S.d, 120) ∨ r ∈ os ∨ S.Local k r)
    (stream : ShaStream.At heap S.d out) :
    Bench p H S k n os link first (cost + more) out heap := by
  have line : Line p H S (k + 8 + n) out heap := h.toLine.after e (fun r mem x one => by
    rcases inside r mem with rfl | owned | ⟨l, base, _, fits⟩
    · exact h.sink.apart x one
    · exact (h.extra r owned).apart x one
    rw [base]
    exact h.frame.spare (by change l + r.2 ≤ k + 8 + n; omega) x one) stream
  refine ⟨line, fun o one => (h.extra o one).after e.grown, h.effect.trans (e.mono fun r mem => ?_),
    ?_⟩
  · rcases inside r mem with rfl | owned | ⟨l, base, _, fits⟩
    · exact ⟨_, .head _, .refl _⟩
    · exact ⟨r, .tail _ (List.mem_append_left _ owned), .refl r⟩
    exact ⟨_, .tail _ (List.mem_append_right _ (.head _)), l, base, fits⟩
  have eq := h.slot e (off := 0) (w := 8) (by omega) fun r mem =>
    (inside r mem).imp_right (.imp_right fun ⟨l, base, high, fits⟩ =>
      ⟨l, base, .inr (by omega), by omega⟩)
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at eq
  exact eq.trans h.link

/-- A call that writes only spill slots does not change the message. -/
theorem Bench.quiet (h : Bench p H S k n os link first cost msg m)
    (e : GoEffect p writerAssert H S.sp rs more m heap) (inside : ∀ r ∈ rs, S.Local k r) :
    Bench p H S k n os link first (cost + more) msg heap := by
  refine h.step e (fun r mem => .inr (.inr (inside r mem))) (h.sink.after e fun r mem => ?_).stream
  obtain ⟨l, base, _, fits⟩ := inside r mem
  rw [base]
  exact h.sink.frame h.frame (by change l + r.2 ≤ k + 8 + n; omega)

/-- Stores to an owned object keep the facts. -/
theorem Bench.fill (h : Bench p H S k n os link first cost msg m) {o : Word × Nat} (one : o ∈ os)
    (gap : DisjointRead o.1 o.2 S.d 120) (writes : Framed m heap o.1 o.2) :
    Bench p H S k n os link first cost msg heap :=
  h.step ((h.extra o one).own (.head _) (.framed writes (List.mem_singleton_self _)))
    (fun _ mem => .inr (.inl (List.mem_singleton.mp mem ▸ one))) (h.sink.stream.after writes gap)

/-- Stores to an object that was free at the entry are not visible. -/
theorem Bench.fresh (h : Bench p H S k n os link first cost msg m) {o : Word} {l : Nat}
    (object : GoOwned p H (S.area (k + 8 + n)) S.I o l m) (gap : DisjointRead o l S.d 120)
    (free : ∀ i, i < l → ¬H.live first (o + word i)) (writes : Changes [(o, l)] m heap) :
    Bench p H S k n os link first cost msg heap := by
  have e : GoEffect p writerAssert H S.sp [(o, l)] 0 m heap := object.own (.head _) writes
  have line : Line p H S (k + 8 + n) msg heap := h.toLine.after e
    (fun r mem x one => by
      obtain rfl := List.mem_singleton.mp mem
      exact object.apart x one)
    (h.sink.after e fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact gap).stream
  refine ⟨line, fun q one => (h.extra q one).after e.grown, h.effect.fresh free writes, ?_⟩
  have eq : readLE heap (S.sp + word 0) 8 = readLE m (S.sp + word 0) 8 :=
    e.read (h.frame.slot (by change 0 + 8 ≤ k + 8 + n; omega)) fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact (object.frame h.frame (by change 0 + 8 ≤ k + 8 + n; omega)).flip
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at eq
  exact eq.trans h.link

/-- A part of the frame above the spill area of a callee is an object for it. -/
theorem Line.part {top d up off l : Nat} (h : Line p H S top msg m) (deep : d ≤ S.depth)
    (high : up ≤ off) (fits : off + l ≤ top) :
    GoOwned p H ⟨S.sp, d, up⟩ S.I (S.sp + word off) l m where
  read := h.frame.held.high h.frame.held.read fits
  write := h.frame.held.high h.frame.held.write fits
  safe := h.frame.slot fits
  off := ⟨(h.frame.held.high h.frame.held.read fits).1, fun i hi => by
    have whole := h.frame.held.write.1
    have low := h.frame.held.deep
    change (S.sp - word S.depth).toNat + (S.depth + top) ≤ 2 ^ 64 at whole
    change H.floor + S.depth ≤ S.sp.toNat at low
    have place := S.sp.isLt
    rw [StackArea.below_nat (by omega)] at whole
    change d + up ≤ (S.sp + word off + BitVec.ofNat 64 i - (S.sp - word d)).toNat
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega⟩
  apart := fun x one => h.frame.spare fits x one

/-- The saved link can be read. -/
theorem Bench.access (h : Bench p H S k n os link first cost msg m) :
    DataAccess p.readable S.sp 8 := by
  have a := h.frame.load (off := 0) (by change 0 + 8 ≤ k + 8 + n; omega) (by decide)
  rwa [show (S.area (k + 8 + n)).sp + word 0 = S.sp from BitVec.add_zero _] at a

/-- The whole frame with the spill area can be used. -/
theorem Bench.area (h : Bench p H S k n os link first cost msg m) :
    Span p.writable S.sp (k + 8 + n) ∧ Span p.readable S.sp (k + 8 + n) ∧ S.sp.toNat % 8 = 0 := by
  have frame := h.frame
  have w := frame.held.high (off := 0) (n := k + 8 + n) frame.held.write (Nat.zero_add _).le
  have r := frame.held.high (off := 0) (n := k + 8 + n) frame.held.read (Nat.zero_add _).le
  rw [show (S.area (k + 8 + n)).sp + word 0 = S.sp from BitVec.add_zero _] at w r
  exact ⟨w, r, frame.aligned⟩

/-- The caller of a routine sees changes only in the digest, the owned objects
and its spill slots. -/
theorem lift_zone {top : Nat} {T : Spot} (whole : GoFrame p H (T.area top) T.g T.I T.start first)
    (h : GoEffect p writerAssert H (T.push k).sp ((T.d, 120) :: (os ++ zone (T.push k).sp k n)) cost
      first m) (deep : k ≤ T.depth) :
    GoEffect p writerAssert H T.sp ((T.d, 120) :: (os ++ [(T.sp + 8, n)])) cost first m := by
  refine whole.lift deep h fun r mem => ?_
  simp only [zone, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | owned | rfl | rfl
  · exact .inr ⟨_, .head _, .refl _⟩
  · exact .inr ⟨_, .tail _ (List.mem_append_left _ owned), .refl _⟩
  · exact .inl (.refl _)
  refine .inr ⟨_, .tail _ (List.mem_append_right _ (.head _)), 0, ?_, by dsimp only; omega⟩
  dsimp only
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← word, ← Spot.pop]
  exact (BitVec.add_zero _).symm

/-- A larger cost is also a bound. -/
theorem Bench.weaken (h : Bench p H S k n os link first cost msg m) (le : cost ≤ more) :
    Bench p H S k n os link first more msg m :=
  { h with effect := h.effect.weaken le }

/-- The routine calls the digest's Write method on a slice. -/
theorem Bench.write (h : Bench p H S k n os link first cost msg m) {e fee cap : Nat} {src : Word}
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
      t.regs 12 = 0 → GoEffect p writerAssert H S.sp [(S.d, 120), (S.sp + 8, 32)] 0 m t.mem →
      Bench p H S k n os link first cost (msg ++ input) t.mem → Served p lib post t) :
    Served p lib post u := by
  subst mem
  have enter := h.frame.enter (d := e) (top := 40) deep (by change 40 ≤ k + 8 + n; omega)
  have sink := h.sink.enter h.frame (k := e) (top := 40) deep (by change 40 ≤ k + 8 + n; omega)
  have answers := calls.write S.I S.start msg input u
    ⟨pc, code.now h.frame, even, by rw [stack, thread]; exact enter⟩
    (by rw [stack, digest]; exact sink) short len (by omega)
    (by
      rw [stack, ptr]
      exact source.enter h.frame deep (by change 40 ≤ k + 8 + n; omega))
    (by rw [digest, ptr]; exact .single apart) (by rw [ptr, len]; exact bytes)
  refine .call answers.1 answers.2.1 fun t reply => ?_
  obtain ⟨⟨tpc, t2, t27⟩, stream, effect⟩ := answers.2.2 t reply
  obtain ⟨t11, t12⟩ := calls.silent u t pc reply
  rw [stack] at t2 effect
  rw [digest] at stream effect
  refine next t tpc t2 (t27.trans thread) t11 t12 effect (h.step effect (fun r mem => ?_) stream)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl rfl
  exact .inr (.inr ⟨8, rfl, le_rfl, by dsimp only; omega⟩)

end BtcLean.Impl.ISA.RV64.Wire
