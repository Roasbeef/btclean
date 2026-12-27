import BtcLean.Impl.ISA.GoRenew
import BtcLean.Impl.ISA.RV64.WireLine

/-!
  # Inside a serializer routine on RV64

  A routine runs a few instructions, calls another function and goes on. This
  module follows one frame from the prologue to the return. The routine may
  own some objects in addition to the one behind the writer, such as a buffer
  for integers.

  Checked claims:
  * Stores to the frame, stores to an owned object and calls keep the facts of
    the frame.
  * A stack slot keeps its value over every call that does not spill there.
  * After the return the caller sees a change only behind the writer, in the
    owned objects and in the spill slots.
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
  /-- They do not meet the ranges behind the writer. -/
  clear : ∀ o ∈ os, ∀ r ∈ S.port.parts m, DisjointRead o.1 o.2 r.1 r.2
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H S.sp (S.port.parts first ++ os ++ zone S.sp k n) cost first m
  /-- What the writer took since the entry. -/
  took : S.port.Took p H msg first m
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

/-- The facts after stores to the frame. The ranges behind the writer stay in
place. -/
theorem Line.stores (h : Line p H S (k + 8 + n) msg m) (writes : Changes (zone S.sp k n) m heap) :
    Line p H S (k + 8 + n) msg heap ∧ GoEffect p writerAssert H S.sp (zone S.sp k n) 0 m heap ∧
      S.port.parts heap = S.port.parts m ∧ S.port.Took p H msg m heap :=
  have e := own h writes
  have ⟨_, same, took⟩ := h.sink.after e fun r mem => own_spare h (h.sink.owned r mem)
  ⟨h.after e (zone_apart h) took, e, same, took⟩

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
    (clear : ∀ o ∈ os, ∀ r ∈ S.port.parts first, DisjointRead o.1 o.2 r.1 r.2)
    (writes : Changes (zone S.sp k n) first m) (saved : readLE m S.sp 8 = link) :
    Bench p H S k n os link first 0 msg m :=
  have ⟨line, e, same, took⟩ := h.stores writes
  ⟨line, fun o one => (extra o one).after e.grown, by rw [same]; exact clear,
    e.mono fun r mem => ⟨r, List.mem_append_right _ mem, .refl r⟩, took, saved⟩

/-- Stores to the frame keep the facts. -/
theorem Bench.store (h : Bench p H S k n os link first cost msg m)
    (writes : Changes (zone S.sp k n) m heap) (saved : readLE heap S.sp 8 = readLE m S.sp 8) :
    Bench p H S k n os link first cost msg heap :=
  have ⟨line, e, same, took⟩ := h.stores writes
  ⟨line, fun o one => (h.extra o one).after e.grown, by rw [same]; exact h.clear,
    h.effect.trans (e.mono fun r mem => ⟨r, List.mem_append_right _ mem, .refl r⟩),
    h.took.trans took h.effect.grown e.grown, saved.trans h.link⟩

/-- A stack slot does not meet an owned object. -/
theorem Bench.object (h : Bench p H S k n os link first cost msg m) {o : Word × Nat}
    (one : o ∈ os) {off w : Nat} (fits : off + w ≤ k + 8 + n) :
    DisjointRead (S.sp + word off) w o.1 o.2 := (h.extra o one).frame h.frame fits

/-- A stack slot keeps its value over a call that does not spill there. -/
theorem Bench.slot (h : Bench p H S k n os link first cost msg m)
    (e : GoEffect p writerAssert H S.sp rs more m heap) {off w : Nat} (fits : off + w ≤ k + 8 + n)
    (away : ∀ r ∈ rs, r ∈ S.port.parts m ∨ r ∈ os ∨
      ∃ l, r.1 = S.sp + word l ∧ (l + r.2 ≤ off ∨ off + w ≤ l) ∧ l + r.2 ≤ k + 8 + n) :
    readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w := by
  refine e.read (h.frame.slot fits) fun r mem => ?_
  rcases away r mem with part | one | ⟨l, base, gap, inner⟩
  · exact ((h.sink.owned r part).frame h.frame fits).flip
  · exact (h.object one fits).flip
  rw [base]
  exact h.frame.clear gap fits inner

/-- A call that writes the ranges behind the writer, the owned objects and spill
slots keeps the facts. -/
theorem Bench.step (h : Bench p H S k n os link first cost msg m)
    (e : GoEffect p writerAssert H S.sp rs more m heap)
    (inside : ∀ r ∈ rs, r ∈ S.port.parts m ∨ r ∈ os ∨ S.Local k r)
    (took : S.port.Took p H out m heap) :
    Bench p H S k n os link first (cost + more) out heap := by
  have line : Line p H S (k + 8 + n) out heap := h.toLine.after e (fun r mem x one => by
    rcases inside r mem with part | owned | ⟨l, base, _, fits⟩
    · exact (h.sink.owned r part).apart x one
    · exact (h.extra r owned).apart x one
    rw [base]
    exact h.frame.spare (by change l + r.2 ≤ k + 8 + n; omega) x one) took
  refine ⟨line, fun o one => (h.extra o one).after e.grown, fun o one r mem => ?_,
    h.effect.renew e fun r mem => ?_, h.took.trans took h.effect.grown e.grown, ?_⟩
  · rcases took.fresh r mem with old | free
    · exact h.clear o one r old
    exact ((h.extra o one).miss free).flip
  · rcases inside r mem with part | owned | ⟨l, base, _, fits⟩
    · rcases h.took.fresh r part with old | free
      · exact .inl ⟨r, List.mem_append_left _ (List.mem_append_left _ old), .refl r⟩
      exact .inr free
    · exact .inl ⟨r, List.mem_append_left _ (List.mem_append_right _ owned), .refl r⟩
    exact .inl ⟨_, List.mem_append_right _ (.head _), l, base, fits⟩
  have eq := h.slot e (off := 0) (w := 8) (by omega) fun r mem =>
    (inside r mem).imp_right (.imp_right fun ⟨l, base, high, fits⟩ =>
      ⟨l, base, .inr (by omega), by omega⟩)
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at eq
  exact eq.trans h.link

/-- A call that writes only spill slots does not change the message. -/
theorem Bench.quiet (h : Bench p H S k n os link first cost msg m)
    (e : GoEffect p writerAssert H S.sp rs more m heap) (inside : ∀ r ∈ rs, S.Local k r) :
    Bench p H S k n os link first (cost + more) msg heap := by
  refine h.step e (fun r mem => .inr (.inr (inside r mem)))
    (h.sink.after e fun q part r mem => ?_).2.2
  obtain ⟨l, base, _, fits⟩ := inside r mem
  rw [base]
  exact (h.sink.owned q part).frame h.frame (by change l + r.2 ≤ k + 8 + n; omega)

private theorem marked (h : Bench p H S k n os link first cost msg m) {o : Word × Nat}
    (one : o ∈ os) (writes : Changes [o] m heap) : GoEffect p writerAssert H S.sp [o] 0 m heap :=
  (h.extra o one).own (.head _) writes

/-- Stores to an owned object keep the slots of the frame. -/
theorem Bench.keep (h : Bench p H S k n os link first cost msg m) {o : Word × Nat} (one : o ∈ os)
    (writes : Changes [o] m heap) {off w : Nat} (fits : off + w ≤ k + 8 + n) :
    readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w :=
  h.slot (marked h one writes) fits fun _ mem => .inr (.inl (List.mem_singleton.mp mem ▸ one))

/-- Stores to an owned object keep the facts. -/
theorem Bench.mark (h : Bench p H S k n os link first cost msg m) {o : Word × Nat} (one : o ∈ os)
    (writes : Changes [o] m heap) : Bench p H S k n os link first cost msg heap := by
  have e := marked h one writes
  exact h.step e (fun _ mem => .inr (.inl (List.mem_singleton.mp mem ▸ one)))
    (h.sink.after e fun r part => .single (h.clear o one r part)).2.2

/-- The same for a list of stores in one range. -/
theorem Bench.fill (h : Bench p H S k n os link first cost msg m) {o : Word × Nat} (one : o ∈ os)
    (writes : Framed m heap o.1 o.2) : Bench p H S k n os link first cost msg heap :=
  h.mark one (.framed writes (List.mem_singleton_self _))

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

/-- The caller of a routine sees changes only in the objects and in the spill
slots of the routine. -/
theorem lift_zone {top : Nat} {T : Spot} (whole : GoFrame p H (T.area top) T.g T.I T.start first)
    (h : GoEffect p writerAssert H (T.push k).sp (os ++ zone (T.push k).sp k n) cost first m)
    (deep : k ≤ T.depth) :
    GoEffect p writerAssert H T.sp (os ++ [(T.sp + 8, n)]) cost first m := by
  refine whole.lift deep h fun r mem => ?_
  simp only [zone, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
  rcases mem with owned | rfl | rfl
  · exact .inr ⟨_, List.mem_append_left _ owned, .refl _⟩
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_append_right _ (.head _), 0, ?_, by dsimp only; omega⟩
  dsimp only
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← word, ← Spot.pop]
  exact (BitVec.add_zero _).symm

/-- A larger cost is also a bound. -/
theorem Bench.weaken (h : Bench p H S k n os link first cost msg m) (le : cost ≤ more) :
    Bench p H S k n os link first more msg m :=
  { h with effect := h.effect.weaken le }

/-- The heap still has room. -/
theorem Bench.room (h : Bench p H S k n os link first cost msg m)
    (enough : cost + more ≤ H.room first) : more ≤ H.room m := by
  have := h.effect.grown.room
  omega

/-- The routine calls the Write method on a slice. -/
theorem Bench.write (h : Bench p H S k n os link first cost msg m) {e cap : Nat} {src : Word}
    (serves : S.Serves p lib H e) (deep : e ≤ S.depth) (space : 40 ≤ k)
    (pc : u.pc = S.entry) (even : u.regs 1 &&& ~~~1 = u.regs 1)
    (stack : u.regs 2 = S.sp) (thread : u.regs 27 = S.g) (object : u.regs 10 = S.d)
    (ptr : u.regs 11 = src) (len : u.regs 12 = word input.length)
    (room : (u.regs 13).toNat = cap) (enough : input.length ≤ cap) (legal : cap < 2 ^ 63)
    (mem : u.mem = m)
    (source : Source p H (S.area (k + 8 + n)) m src input.length)
    (apart : Clear (S.port.parts m) src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (short : S.kind.Fits (msg.length + input.length)) (cash : cost + S.kind.fee ≤ H.room first)
    (next : ∀ t, t.pc = u.regs 1 → t.regs 2 = S.sp → t.regs 27 = S.g → t.regs 11 = 0 →
      GoEffect p writerAssert H S.sp (S.port.parts m ++ [(S.sp + 8, 32)]) S.kind.fee m t.mem →
      Bench p H S k n os link first (cost + S.kind.fee) (msg ++ input) t.mem →
      Served p lib post t) : Served p lib post u := by
  subst mem
  have fits : 40 ≤ k + 8 + n := by omega
  have enter := h.frame.enter (d := e) (top := 40) deep fits
  have sink := h.sink.enter h.frame (d := e) (top := 40) deep fits
  have read := source.enter h.frame deep fits
  have paid := h.room cash
  -- Both methods promise the same result.
  have done : Served p lib (fun t => Back u t ∧ t.regs 11 = 0 ∧
      S.port.Took p H (msg ++ input) u.mem t.mem ∧ GoEffect p writerAssert H S.sp
        (S.port.parts u.mem ++ [(S.sp + 8, 32)]) S.kind.fee u.mem t.mem) u := by
    clear next h
    obtain ⟨sp, depth, g, tab, d, b, _ | ⟨fee, most⟩, I, start⟩ := S
    · obtain ⟨sha, fee, calls⟩ := serves
      dsimp only at stack object
      have answers := calls.write I start msg input u
        ⟨pc, sha.now enter, even, by rw [stack, thread]; exact enter⟩
        (by rw [stack, object]; exact sink) short len (by omega) (by omega)
        (by rw [stack, ptr]; exact read) (by rw [object, ptr]; exact apart)
        (by rw [ptr, len]; exact bytes)
      refine .call answers.1 answers.2.1 fun t reply => .done ?_
      obtain ⟨back, stream, e⟩ := answers.2.2 t reply
      rw [object, stack] at e
      rw [object] at stream
      exact ⟨back, (calls.silent u t pc reply).1, stream, e⟩
    obtain ⟨text, -, calls⟩ := serves
    dsimp only at stack object
    obtain ⟨base, size, holds⟩ := sink
    have first : readLE u.mem d 8 = base := holds.holds.base
    have last : readLE u.mem (d + 16) 8 = size := holds.holds.room
    have parts : [(d, 40), (readLE u.mem d 8, (readLE u.mem (d + 16) 8).toNat)] =
        [(d, 40), (base, size.toNat)] := by rw [first, last]
    change Clear [(d, 40), (readLE u.mem d 8, (readLE u.mem (d + 16) 8).toNat)] _ _ at apart
    refine (calls.write I start base size msg input u (fun _ mem => mem) (fun _ _ => rfl)
      ⟨pc, text.now enter, even, by rw [stack, thread]; exact enter⟩
      (by rw [stack, object]; exact holds) short paid len (by omega)
      (by rw [stack, ptr]; exact read) (by rw [object, ptr, ← parts]; exact apart)
      (by rw [ptr, len]; exact bytes)).mono fun t ⟨back, ok, took, e⟩ => ?_
    rw [object] at took
    rw [object, stack] at e
    refine ⟨back, ok, ?_, ?_⟩
    · change Appends p H d (readLE u.mem d 8) (readLE u.mem (d + 16) 8) _ _ _
      rwa [first, last]
    change GoEffect p writerAssert H sp ([(d, 40), (readLE u.mem d 8,
      (readLE u.mem (d + 16) 8).toNat)] ++ [(sp + 8, 32)]) fee u.mem t.mem
    rw [parts]
    exact e
  refine done.bind fun t ⟨⟨tpc, t2, t27⟩, ok, took, e⟩ => ?_
  refine next t tpc (t2.trans stack) (t27.trans thread) ok e (h.step e (fun r mem => ?_) took)
  rcases List.mem_append.mp mem with part | mem
  · exact .inl part
  obtain rfl := List.mem_singleton.mp mem
  exact .inr (.inr ⟨8, rfl, le_rfl, by dsimp only; omega⟩)

end BtcLean.Impl.ISA.RV64.Wire
