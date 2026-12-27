import BtcLean.Impl.ISA.ObjectSeat
import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.SigHashesTools
import BtcLean.Impl.ISA.SigHashesDigest

/-!
  # The state of btcd's newTxSigHashes on RV64

  newTxSigHashes allocates an object with eight hashes. After each call it
  copies the hash from the result area to its frame and from there to the
  object. This module gives the state between two calls and the rules for the
  copy loops and the calls.

  Checked claims:
  * A copy loop to the frame or to the object keeps the other known words.
  * A call of a hash function leaves its hash in the result area.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.ByteLoop (store4)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked address of the function. -/
abbrev body : Word := btcdRV64NewTxSigHashesBodyBase

/-- The parts of the stack that the function may change: its frame, and the
spill slots of the caller. -/
abbrev bodyArea : List (Nat × Nat) := [(0, 280), (288, 32)]

/-- The words that the function keeps after the scan of the inputs: its
arguments, the result, and the two flag bytes that tell which hashes are needed. -/
abbrev bodyFields (link tx ptr len cap o v0 v1 : Word) : Fields :=
  [(272, 8, o), (288, 8, tx), (296, 8, ptr), (304, 8, len), (312, 8, cap), (138, 1, v1 &&& 0xff),
    (139, 1, v0 &&& 0xff), (0, 8, link)]

/-- The state of newTxSigHashes at the program counter `pc`. The frame has the
known words `l`, and the result at `o` has the known words `known`. -/
structure Filling (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o pc : Word) (l known : Fields) (cost : Nat) (s : State) : Prop where
  /-- The program counter. -/
  pc : s.pc = pc
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The frame and the result. -/
  seat : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known cost s.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o a b w x base : Word}
  {depth cost more e fee most k n off i : Nat} {I : Word → Prop} {start m : Memory}
  {l l' known known' : Fields} {s t : State} {code : Array (BitVec 8)} {post : State → Prop}
  {hash : List UInt8} {area : List (Nat × Nat)} {A : StackArea} {v : Nat → Word}

/-- Four stores to the frame. -/
theorem _root_.BtcLean.Impl.ISA.ObjectSeat.save4
    (h : ObjectSeat writerAssert p H A g I start area o n l known cost m) (off : Nat)
    (avoid : Avoid l [(off, 32)] A.top) (fits : Within [(off, 32)] area)
    (inner : off + 32 ≤ A.top) :
    ObjectSeat writerAssert p H A g I start area o n (quad off v ++ l) known cost
      (store4 m (A.sp + word off) v) := by
  have part (c : Nat) (low : off ≤ c) (high : c + 16 ≤ off + 32) : Within [(c, 16)] area :=
    fun r one => by
      obtain rfl := List.mem_singleton.mp one
      obtain ⟨q, mem, a, b⟩ := fits _ (List.mem_singleton_self _)
      exact ⟨q, mem, by dsimp only at a b ⊢; omega, by dsimp only at a b ⊢; omega⟩
  have h1 := h.savePair (w := v 0) (w' := v 1) off (avoidPart avoid (Nat.le_refl _) (by omega))
    (part off (Nat.le_refl _) (by omega)) (by omega)
  have h2 := h1.savePair (w := v 2) (w' := v 3) (off + 16) (fun q mem => by
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · refine ⟨by dsimp only; omega, fun r one => ?_⟩
      obtain rfl := List.mem_singleton.mp one
      dsimp only
      omega
    · refine ⟨by dsimp only; omega, fun r one => ?_⟩
      obtain rfl := List.mem_singleton.mp one
      dsimp only
      omega
    exact avoidPart avoid (Nat.le_add_right _ _) (by omega) q mem) (part (off + 16) (by omega)
      (by omega)) (by omega)
  have at_ (k : Nat) : A.sp + word (off + k) = A.sp + word off + word k := by
    rw [BitVec.add_assoc]
    exact congrArg (A.sp + ·) (BitVec.ofNat_add _ _)
  rw [Nat.add_assoc, at_ 8, at_ 16, at_ 24] at h2
  refine h2.forget (fun q mem => ?_) fun _ h => h
  simp only [quad, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
  tauto

/-- Four stores to the object. -/
theorem _root_.BtcLean.Impl.ISA.ObjectSeat.fill4
    (h : ObjectSeat writerAssert p H A g I start area o n l known cost m) (off : Nat)
    (avoid : Avoid known [(off, 32)] n) (inner : off + 32 ≤ n) :
    ObjectSeat writerAssert p H A g I start area o n l (quad off v ++ known) cost
      (store4 m (o + word off) v) := by
  have h1 := h.fillPair (w := v 0) (w' := v 1) off (avoidPart avoid (Nat.le_refl _) (by omega))
    (by omega)
  have h2 := h1.fillPair (w := v 2) (w' := v 3) (off + 16) (fun q mem => by
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · refine ⟨by dsimp only; omega, fun r one => ?_⟩
      obtain rfl := List.mem_singleton.mp one
      dsimp only
      omega
    · refine ⟨by dsimp only; omega, fun r one => ?_⟩
      obtain rfl := List.mem_singleton.mp one
      dsimp only
      omega
    exact avoidPart avoid (Nat.le_add_right _ _) (by omega) q mem) (by omega)
  have at_ (k : Nat) : o + word (off + k) = o + word off + word k := by
    rw [BitVec.add_assoc]
    exact congrArg (o + ·) (BitVec.ofNat_add _ _)
  rw [Nat.add_assoc, at_ 8, at_ 16, at_ 24] at h2
  refine h2.forget (fun _ h => h) fun q mem => ?_
  simp only [quad, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
  tauto

/-- Four equal words make equal stores. -/
theorem sameFour {d src : Word} (same : ∀ j, j < 4 → words m src j = v j) :
    (store4 m d fun j => readLE m (src + word (8 * j)) 8) = store4 m d v := by
  have at_ (j : Nat) (lt : j < 4) : readLE m (src + word (8 * j)) 8 = v j := same j lt
  simp only [store4]
  rw [at_ 0 (by decide), at_ 1 (by decide), at_ 2 (by decide), at_ 3 (by decide)]

/-- One store to the frame. -/
theorem seatOne {pc : Word} {r : Nat → Word}
    (h : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known cost m)
    (linked : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] 320)
    (fits : Within [(off, k)] bodyArea) (slot : Slot 320 (word off) k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256
      ((off, k, x) :: l) known cost q → Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post)
    (inner : off + k ≤ 320 := by decide) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off k avoid fits inner (value m)
  exact ⟨h.locals.frame.grant slot, run _ next (linked.now next.locals.frame)⟩

namespace Filling

local notation "At" => Filling p H sp g depth I start o

/-- An aligned word of the frame can be read. -/
theorem get (h : At a l known cost s) {q : Word} (slot : Slot 320 q k) :
    DataAccess p.readable (sp + q) k := h.seat.locals.frame.get slot

/-- A known word of the frame. -/
theorem know (h : At a l known cost s) (f : Nat × Nat × Word)
    (mem : f ∈ l) : readLE s.mem (sp + word f.1) f.2.1 = f.2.2 := h.seat.locals.holds f mem

/-- Some known words are no longer needed. -/
theorem forget (h : At a l known cost s) (sub : ∀ q ∈ l', q ∈ l)
    (sub' : ∀ q ∈ known', q ∈ known) : At a l' known' cost s :=
  { h with seat := h.seat.forget sub sub' }

/-- The state needs only the memory and three registers. -/
theorem goto (h : At a l known cost s) (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g)
    (same : t.mem = s.mem) : At b l known cost t :=
  ⟨at_.1, at_.2.1, at_.2.2, by rw [same]; exact h.seat⟩

/-- The function may take more from the heap. -/
theorem spend (h : At a l known cost s) {next : Nat} (le : cost ≤ next) : At a l known next s :=
  { h with seat := { h.seat with locals := { h.seat.locals with
    effect := h.seat.locals.effect.weaken le } } }

/-- The callee sees the frame of the function. -/
theorem lent (h : At a l known cost s) (top : Nat) (fits : top ≤ 320) :
    GoFrame p H ⟨s.regs 2, depth, top⟩ (s.regs 27) I s.mem s.mem := by
  rw [h.stack, h.thread]
  exact h.seat.locals.frame.rebase.enter (Nat.le_refl _) fits

/-- A copy loop moves a hash inside the frame. -/
theorem copied (h : At a l known cost s) (linked : Linked p I start (a, ByteLoop.fromLocal))
    (from_ : s.regs 8 = sp + word i) (to_ : s.regs 7 = sp + word off)
    (stop : s.regs 6 = sp + word i + 32) (held : ∀ f ∈ quad i v, f ∈ l)
    (gap : off + 32 ≤ i ∨ i + 32 ≤ off) (low : i + 32 ≤ 320) (avoid : Avoid l [(off, 32)] 320)
    (fits : Within [(off, 32)] bodyArea) (inner : off + 32 ≤ 320) :
    CheckedArrives p s fun u => At (a + 72) (quad off v ++ l) known cost u ∧
      ∀ k, k ≠ 5 → k ≠ 8 → k ≠ 7 → u.regs k = s.regs k := by
  have frame := h.seat.locals.frame
  obtain ⟨u, run, pc, keep, mem⟩ := (ByteLoop.roundLocal linked.1).loop (r := s.regs) (m := s.mem)
    linked.1 (linked.now frame) (by rw [stop, from_])
    (by rw [from_, to_]; exact frame.clear gap low inner)
    (by rw [from_]; exact frame.held.high frame.held.read low)
    (by rw [to_]; exact frame.held.high frame.held.write inner)
  refine from_pc h.pc ⟨u, run, ⟨pc, (keep 2 (by decide) (by decide) (by decide)).trans h.stack,
    (keep 27 (by decide) (by decide) (by decide)).trans h.thread, ?_⟩, keep⟩
  have same (j : Nat) (lt : j < 4) := quad_words (fun f mem => h.know f (held f mem)) j lt
  have next := h.seat.save4 (v := v) off avoid fits inner
  rw [mem, to_, from_, sameFour same]
  exact next

/-- A copy loop moves a hash to the result. -/
theorem filled (h : At a l known cost s) (linked : Linked p I start (a, ByteLoop.fromLocal))
    (from_ : s.regs 8 = sp + word i) (to_ : s.regs 7 = o + word off)
    (stop : s.regs 6 = sp + word i + 32) (held : ∀ f ∈ quad i v, f ∈ l)
    (low : i + 32 ≤ 320) (avoid : Avoid known [(off, 32)] 256) (inner : off + 32 ≤ 256) :
    CheckedArrives p s fun u => At (a + 72) l (quad off v ++ known) cost u ∧
      ∀ k, k ≠ 5 → k ≠ 8 → k ≠ 7 → u.regs k = s.regs k := by
  have frame := h.seat.locals.frame
  have object := h.seat.object
  obtain ⟨u, run, pc, keep, mem⟩ := (ByteLoop.roundLocal linked.1).loop (r := s.regs) (m := s.mem)
    linked.1 (linked.now frame) (by rw [stop, from_])
    (by rw [from_, to_]
        exact ((object.frame (off := i) (l := 32) frame low).field off 32 inner).flip)
    (by rw [from_]; exact frame.held.high frame.held.read low)
    (by rw [to_]; exact object.write.field off 32 inner)
  refine from_pc h.pc ⟨u, run, ⟨pc, (keep 2 (by decide) (by decide) (by decide)).trans h.stack,
    (keep 27 (by decide) (by decide) (by decide)).trans h.thread, ?_⟩, keep⟩
  have same (j : Nat) (lt : j < 4) := quad_words (fun f mem => h.know f (held f mem)) j lt
  have next := h.seat.fill4 (v := v) off avoid inner
  rw [mem, to_, from_, sameFour same]
  exact next

/-- A callee that writes to the result area returned. -/
theorem answer (h : At a l known cost s) (ret : s.regs 1 = b) (back : Back s t)
    (effect : GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, n)] more s.mem t.mem)
    (avoid : Avoid l [(8, n)] 320) (enough : 32 ≤ n) (small : n ≤ 272) :
    At b (quad 8 (words t.mem (sp + word 8)) ++ l) known (cost + more) t := by
  rw [h.stack] at effect
  have next : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known
      (cost + more) t.mem := h.seat.step (rs := [(8, n)]) effect avoid
    (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨(0, 280), .head _, Nat.zero_le _, by dsimp only; omega⟩)
    (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      dsimp only
      omega)
  have seen := next.locals.known 8 (by dsimp only; omega)
  exact ⟨back.1.trans ret, back.2.1.trans h.stack, back.2.2.trans h.thread,
    { next with locals := seen }⟩

/-- A call of a hash function. -/
theorem call (h : At a l known cost s) (ret : s.regs 1 = b)
    (run : Served p lib (Hashed p H n hash more s) s) (avoid : Avoid l [(8, n)] 320)
    (enough : 32 ≤ n) (small : n ≤ 272)
    (next : ∀ t w, Digest w hash → At b (quad 8 w ++ l) known (cost + more) t →
      Served p lib post t) : Served p lib post s :=
  run.bind fun t ⟨back, bytes, effect⟩ => by
    rw [h.stack] at bytes
    exact next t _ (bytes ▸ .at t.mem (sp + 8)) (h.answer ret back effect avoid enough small)

/-- Sum256 hashes a hash of the result. -/
theorem sum (h : At btcdRV64Sha256TrampolineBase l known cost s)
    (tools : Tools p lib H I start e fee most) (deep : e ≤ depth) (ret : s.regs 1 = b)
    (even : b &&& ~~~1 = b) (r10 : s.regs 10 = o + word off) (r11 : s.regs 11 = 32)
    (r12 : s.regs 12 = 32) (mem : ∀ f ∈ quad off v, f ∈ known) (inner : off + 32 ≤ 256)
    (holds : Digest v hash) (avoid : Avoid l [(8, 56)] 320)
    (next : ∀ t w, Digest w (Sha256.sha256 hash) → At b (quad 8 w ++ l) known cost t →
      Served p lib post t) : Served p lib post s := by
  refine .block (from_pc h.pc (hopSum256 (tools.texts _ (by simp [SigHashes.texts])) s.mem s.regs
    h.seat.locals.frame.same)) fun u ⟨pc, regs, um⟩ => ?_
  have hu := h.goto (b := btcdRV64Sha256Base) ⟨pc, (regs 2 (by decide)).trans h.stack,
    (regs 27 (by decide)).trans h.thread⟩ um
  have frame := hu.seat.locals.frame
  have object := hu.seat.object
  have bytes : ShaReply.argument u.mem (o + word off) 32 = hash :=
    holds.here fun f one => hu.seat.holds f (mem f one)
  have size : hash.length = 32 := by
    rw [← bytes]
    simp [ShaReply.argument]
  have u1 := (regs 1 (by decide)).trans ret
  have u10 := (regs 10 (by decide)).trans r10
  have u11 := (regs 11 (by decide)).trans r11
  have u12 := (regs 12 (by decide)).trans r12
  have code := tools.texts (btcdRV64Sha256Base, btcdRV64Sha256) (by simp [SigHashes.texts])
  have src : Source p H ⟨sp, depth, 320⟩ u.mem (o + word off) 32 :=
    ⟨object.read.field off 32 inner, object.safe.field off 32 inner,
      object.off.field off 32 inner⟩
  refine (tools.sha.single I start hash u ⟨hu.pc, code.now frame, by rw [u1]; exact even, by
        rw [hu.stack, hu.thread]
        exact frame.enter deep (by dsimp only; decide)⟩
    (by have := tools.short; omega) (by rw [u11, size]; rfl) (by rw [u12, size]; decide)
    (by rw [u12]; decide)
    (by
      rw [u10, hu.stack, size]
      exact src.enter frame deep (by dsimp only; decide))
    (by rw [u10, u11]; exact bytes)).run fun t ⟨back, digest, effect⟩ => ?_
  rw [hu.stack] at digest
  exact next t _ (digest ▸ .at t.mem (sp + 8)) (hu.answer (n := 56) (more := 0) u1 back effect
    avoid (by decide) (by decide))

end Filling

end BtcLean.Impl.ISA.RV64.SigHashes
