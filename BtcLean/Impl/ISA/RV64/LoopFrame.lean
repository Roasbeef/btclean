import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.RV64.ByteLoop

/-!
  # The byte loops inside a frame on RV64

  A routine fills 32 bytes of its frame with one of the byte loops. This
  module states the loops for a routine with known words. The four new words
  join the known words, so a second copy of the same 32 bytes needs no lemma
  about ranges.

  Checked claims:
  * A copy loop adds the four words of its source to the known words.
  * Four equal words are 32 equal bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.ByteLoop
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g a b base src : Word} {depth cost top off o : Nat}
  {I : Word → Prop} {start first m q : Memory} {l : Fields} {s : State}
  {area : List (Nat × Nat)} {code sub : Array (BitVec 8)} {w : Nat → Word}

/-- A part of linked code is linked code. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Linked.part (h : Linked p I start (base, code)) (off : Nat)
    (even : off % 2 = 0) (fits : off + sub.size ≤ code.size)
    (same : ∀ i, i < sub.size → code[off + i]! = sub[i]!) :
    Linked p I start (base + word off, sub) := by
  obtain ⟨⟨align, ex⟩, span, image⟩ := h
  refine ⟨⟨?_, ex.field off _ fits⟩, span.field off _ fits, fun i hi => ?_⟩
  · dsimp only at align ⊢
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rw [word, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (image (off + i) (by dsimp only at hi ⊢; omega)).trans (same i hi)

/-- Two runs in a row. -/
theorem _root_.BtcLean.Impl.ISA.RV64.CheckedArrives.next {post out : State → Prop}
    (h : CheckedArrives p s post) (k : ∀ t, post t → CheckedArrives p t out) :
    CheckedArrives p s out := by
  obtain ⟨t, path, done⟩ := h
  obtain ⟨u, more, last⟩ := k t done
  exact ⟨u, path.trans more, last⟩

/-- The four words of 32 bytes at offset `o` of a frame. -/
abbrev quad (o : Nat) (w : Nat → Word) : Fields :=
  [(o, 8, w 0), (o + 8, 8, w 1), (o + 16, 8, w 2), (o + 24, 8, w 3)]

/-- The four words at an address. -/
def words (m : Memory) (a : Word) (i : Nat) : Word := readLE m (a + word (8 * i)) 8

/-- Four equal words are 32 equal bytes. -/
theorem argument_words (same : ∀ i, i < 4 → words m a i = words q b i) :
    ShaReply.argument m a 32 = ShaReply.argument q b 32 := by
  have byte (m : Memory) (a : Word) (i j : Nat) (hj : j < 8) :
      m (a + word (8 * i + j)) = ((words m a i) >>> (8 * j)).truncate 8 := by
    have at_ : a + word (8 * i + j) = a + word (8 * i) + word j := by
      rw [BitVec.add_assoc]
      exact congrArg (a + ·) (BitVec.ofNat_add _ _)
    rw [at_, words]
    simp only [readLE, word]
    interval_cases j <;> bv_decide
  unfold ShaReply.argument
  congr 1
  funext i
  have lt : i.val < 32 := i.isLt
  have split : i.val = 8 * (i.val / 8) + i.val % 8 := (Nat.div_add_mod _ _).symm
  have left := byte m a (i.val / 8) (i.val % 8) (Nat.mod_lt _ (by decide))
  have right := byte q b (i.val / 8) (i.val % 8) (Nat.mod_lt _ (by decide))
  rw [← split] at left right
  exact congrArg UInt8.ofBitVec (left.trans ((congrArg (fun w : Word =>
    (w >>> (8 * (i.val % 8))).truncate 8) (same _ (by omega))).trans right.symm))

/-- The four known words of a frame are the words at that place. -/
theorem quad_words (holds : ∀ f ∈ quad o w, readLE m (sp + word f.1) f.2.1 = f.2.2) (i : Nat)
    (hi : i < 4) : words m (sp + word o) i = w i := by
  have at_ : sp + word o + word (8 * i) = sp + word (o + 8 * i) := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _).symm
  rw [words, at_]
  exact holds (o + 8 * i, 8, w i) (by interval_cases i <;> simp)

/-- Four stores to the frame. -/
theorem _root_.BtcLean.Impl.ISA.GoLocals.fill
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (avoid : Avoid l [(o, 32)] top) (fits : Within [(o, 32)] area) (inner : o + 32 ≤ top) :
    GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area (quad o w ++ l) cost
      (store4 m (sp + word o) w) := by
  have one (l' : Fields) (k : Nat) (low : k ≤ 24) (h : ∀ q ∈ l', q.1 + q.2.1 ≤ top ∧
      (o + 32 ≤ q.1 ∨ q.1 + q.2.1 ≤ o + k)) : Avoid l' [(o + k, 8)] top := fun q mem => by
    refine ⟨(h q mem).1, fun r one => ?_⟩
    obtain rfl := List.mem_singleton.mp one
    have := (h q mem).2
    dsimp only
    omega
  have old (q) (mem : q ∈ l) (k : Nat) :
      q.1 + q.2.1 ≤ top ∧ (o + 32 ≤ q.1 ∨ q.1 + q.2.1 ≤ o + k) := by
    have := (avoid q mem).2 _ (List.mem_singleton_self _)
    dsimp only at this
    exact ⟨(avoid q mem).1, by omega⟩
  have fit (k : Nat) (low : k ≤ 24) : Within [(o + k, 8)] area := fun r one => by
    obtain rfl := List.mem_singleton.mp one
    obtain ⟨q, mem, a, b⟩ := fits _ (List.mem_singleton_self _)
    exact ⟨q, mem, by dsimp only at a b ⊢; omega, by dsimp only at a b ⊢; omega⟩
  have h0 := h.save (w := w 0) (o + 0) 8 (one l 0 (by omega) fun q mem => old q mem 0)
    (fit 0 (by omega))
    (by dsimp only; omega) (Scan.read_eight _ _ _)
  have h1 := h0.save (w := w 1) (o + 8) 8 (one _ 8 (by omega) (by
    simp only [List.forall_mem_cons]
    exact ⟨⟨by omega, by omega⟩, fun q mem => old q mem 8⟩)) (fit 8 (by omega))
      (by dsimp only; omega)
    (Scan.read_eight _ _ _)
  have h2 := h1.save (w := w 2) (o + 16) 8 (one _ 16 (by omega) (by
    simp only [List.forall_mem_cons]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun q mem => old q mem 16⟩))
    (fit 16 (by omega)) (by dsimp only; omega) (Scan.read_eight _ _ _)
  have h3 := h2.save (w := w 3) (o + 24) 8 (one _ 24 (by omega) (by
    simp only [List.forall_mem_cons]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      fun q mem => old q mem 24⟩)) (fit 24 (by omega)) (by dsimp only; omega)
      (Scan.read_eight _ _ _)
  have at_ (k : Nat) : sp + word (o + k) = sp + word o + word k := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _)
  rw [at_ 8, at_ 16, at_ 24] at h3
  refine h3.forget fun q mem => ?_
  simp only [quad, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
  tauto

namespace ReadyIn

variable {x y : Nat}

/-- A copy loop fills 32 bytes of the frame. -/
theorem copied (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (linked : Linked p I start (a, code)) (round : TextAccess p a code.size → Round p a code x y)
    (from_ : s.regs x = src) (to_ : s.regs y = sp + word o) (stop : s.regs 6 = src + 32)
    (read : Span p.readable src 32) (apart : DisjointRead (sp + word o) 32 src 32)
    (avoid : Avoid l [(o, 32)] top) (fits : Within [(o, 32)] area) (inner : o + 32 ≤ top)
    (other : (x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 27) ∧ y ≠ 2 ∧ y ≠ 6 ∧ y ≠ 27 := by decide) :
    CheckedArrives p s fun u =>
      ReadyIn top area p H sp g depth I start first (a + 72) (quad o (words s.mem src) ++ l) cost
        u ∧ (∀ k, k ≠ 5 → k ≠ x → k ≠ y → u.regs k = s.regs k) := by
  have frame := h.locals.frame
  obtain ⟨u, run, pc, keep, mem⟩ := (round linked.1).loop (r := s.regs) (m := s.mem) linked.1
    (linked.now frame) (by rw [stop, from_]) (by rw [from_, to_]; exact apart)
    (by rw [from_]; exact read) (by rw [to_]; exact frame.held.high frame.held.write inner)
    ⟨other.1.2.1, other.2.2.1⟩
  refine from_pc h.pc ⟨u, run, ⟨pc, ?_, ?_, ?_⟩, keep⟩
  · exact (keep 2 (by decide) other.1.1.symm other.2.1.symm).trans h.stack
  · exact (keep 27 (by decide) other.1.2.2.symm other.2.2.2.symm).trans h.thread
  rw [mem, to_, from_]
  exact h.locals.fill avoid fits inner

/-- A copy loop moves 32 bytes inside the frame. The new words are the old
ones. -/
theorem moved {i : Nat} (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (linked : Linked p I start (a, code)) (round : TextAccess p a code.size → Round p a code x y)
    (from_ : s.regs x = sp + word i) (to_ : s.regs y = sp + word o)
    (stop : s.regs 6 = sp + word i + 32) (gap : o + 32 ≤ i ∨ i + 32 ≤ o) (low : i + 32 ≤ top)
    (avoid : Avoid l [(o, 32)] top) (fits : Within [(o, 32)] area) (inner : o + 32 ≤ top)
    (other : (x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 27) ∧ y ≠ 2 ∧ y ≠ 6 ∧ y ≠ 27 := by decide) :
    CheckedArrives p s fun u =>
      ReadyIn top area p H sp g depth I start first (a + 72)
        (quad o (words s.mem (sp + word i)) ++ l) cost u ∧
        ShaReply.argument u.mem (sp + word o) 32 = ShaReply.argument s.mem (sp + word i) 32 ∧
        (∀ k, k ≠ 5 → k ≠ x → k ≠ y → u.regs k = s.regs k) := by
  have frame := h.locals.frame
  obtain ⟨u, run, hu, keep⟩ := h.copied linked round from_ to_ stop
    (frame.held.high frame.held.read low) (frame.clear gap low inner) avoid fits inner other
  exact ⟨u, run, hu, argument_words fun j hj => quad_words
    (fun f mem => hu.locals.holds f (List.mem_append_left _ mem)) j hj, keep⟩

/-- A copy loop moves 32 bytes from the frame to an object of the routine. -/
theorem sent {i : Nat} (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (linked : Linked p I start (a, code)) (round : TextAccess p a code.size → Round p a code x y)
    (from_ : s.regs x = sp + word i) (to_ : s.regs y = b) (stop : s.regs 6 = sp + word i + 32)
    (own : GoLocals.Fresh p H ⟨sp, depth, top⟩ I first s.mem [(b, 32)]) (low : i + 32 ≤ top)
    (other : (x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 27) ∧ y ≠ 2 ∧ y ≠ 6 ∧ y ≠ 27 := by decide) :
    CheckedArrives p s fun u =>
      ReadyIn top area p H sp g depth I start first (a + 72) l cost u ∧
        GoLocals.Fresh p H ⟨sp, depth, top⟩ I first u.mem [(b, 32)] ∧
        ShaReply.argument u.mem b 32 = ShaReply.argument s.mem (sp + word i) 32 := by
  have frame := h.locals.frame
  have owned := (own _ (List.mem_singleton_self _)).1
  obtain ⟨u, run, pc, keep, mem⟩ := (round linked.1).loop (r := s.regs) (m := s.mem) linked.1
    (linked.now frame) (by rw [stop, from_])
    (by rw [from_, to_]; exact (owned.frame (off := i) (l := 32) frame low).flip)
    (by rw [from_]; exact frame.held.high frame.held.read low) (by rw [to_]; exact owned.write)
    ⟨other.1.2.1, other.2.2.1⟩
  rw [to_, from_] at mem
  have fill : Filled b 32 s.mem (quad 0 (words s.mem (sp + word i))) u.mem := by
    have zero : Filled b 32 s.mem [] s.mem :=
      ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
    have small := owned.write.1
    have f0 := zero.store (w := words s.mem (sp + word i) 0) small 0 8 (List.forall_mem_nil _)
      (by decide) (Scan.read_eight _ _ _)
    have f1 := f0.store (w := words s.mem (sp + word i) 1) small 8 8 (of_decide_eq_true rfl)
      (by decide) (Scan.read_eight _ _ _)
    have f2 := f1.store (w := words s.mem (sp + word i) 2) small 16 8 (of_decide_eq_true rfl)
      (by decide) (Scan.read_eight _ _ _)
    have f3 := f2.store (w := words s.mem (sp + word i) 3) small 24 8 (of_decide_eq_true rfl)
      (by decide) (Scan.read_eight _ _ _)
    rw [show b + word 0 = b from BitVec.add_zero _] at f3
    rw [mem]
    refine ⟨f3.writes, fun f one => f3.inside f ?_, fun f one => f3.holds f ?_⟩ <;>
    · simp only [quad, List.mem_cons, List.not_mem_nil, or_false] at one ⊢
      tauto
  refine from_pc h.pc ⟨u, run, ⟨pc, (keep 2 (by decide) other.1.1.symm other.2.1.symm).trans
    h.stack, (keep 27 (by decide) other.1.2.2.symm other.2.2.2.symm).trans h.thread,
    h.locals.object own fill.writes⟩, fun r one => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨owned.after (owned.own (C := writerAssert) (List.mem_singleton_self _)
      fill.writes).grown, (own _ one).2⟩
  refine argument_words fun j hj => ?_
  have := quad_words (sp := b) fill.holds j hj
  rwa [show b + word 0 = b from BitVec.add_zero _] at this

/-- The zero loop fills 32 bytes of the frame. -/
theorem wiped (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (linked : Linked p I start (a, zeros)) (to_ : s.regs 5 = sp + word o)
    (stop : s.regs 6 = sp + word o + 32) (avoid : Avoid l [(o, 32)] top)
    (fits : Within [(o, 32)] area) (inner : o + 32 ≤ top) :
    CheckedArrives p s fun u =>
      ReadyIn top area p H sp g depth I start first (a + 38) l cost u ∧
        (∀ k, k ≠ 5 → u.regs k = s.regs k) := by
  have frame := h.locals.frame
  obtain ⟨u, run, pc, keep, mem⟩ := zero (r := s.regs) (m := s.mem) linked.1
    (linked.now frame) (by rw [stop, to_]) (by
      rw [to_]; exact frame.held.high frame.held.write inner)
  refine from_pc h.pc ⟨u, run, ⟨pc, ?_, ?_, ?_⟩, keep⟩
  · exact (keep 2 (by decide)).trans h.stack
  · exact (keep 27 (by decide)).trans h.thread
  rw [mem, to_]
  exact (h.locals.fill avoid fits inner).forget fun _ mem => List.mem_append_right _ mem

end ReadyIn

end BtcLean.Impl.ISA.RV64.Taproot
