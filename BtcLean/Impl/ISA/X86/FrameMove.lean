import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.X86.TaprootReady

/-!
  # Vector stores to the frame on x86-64

  The compiler copies a hash of 32 bytes to the frame with two vector moves.
  The source is a heap object or another part of the frame. After the moves the
  four words of the copy are known words of the frame.

  Checked claims:
  * A vector store changes only its two words and keeps the other known words.
  * Four known words of a frame that come from one place hold the bytes of that
    place.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g src base w w' : Word} {depth top cost : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {area : List (Nat × Nat)}
  {code : Array (BitVec 8)} {post : State → Prop}

/-- A routine with this frame calls another routine. -/
theorem ReadyIn.asked {a b : Word} {t : State}
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (deep : 8 ≤ depth) (at_ : Enters a b sp g m t) (canonical : b.toNat < 2 ^ 47) :
    ReadyIn top area p H sp g depth I start first (Calls a b sp g) l cost t :=
  ⟨.of at_ canonical, by rw [at_.2]; exact h.called deep⟩

/-- The four words of 32 bytes at an address, as known words at offset `o` of
a frame. -/
abbrev copied (o : Nat) (m : Memory) (a : Word) : Fields :=
  [(o, 8, readLE m a 8), (o + 8, 8, readLE m (a + 8) 8), (o + 16, 8, readLE m (a + 16) 8),
    (o + 24, 8, readLE m (a + 24) 8)]

/-- The copy holds the bytes of its source. -/
theorem copied_bytes {q : Memory} {o : Nat}
    (holds : ∀ f ∈ copied o m src, readLE q (sp + word f.1) f.2.1 = f.2.2) :
    ShaReply.argument q (sp + word o) 32 = ShaReply.argument m src 32 := by
  have zero : words m src 0 = readLE m src 8 := by
    rw [words, show src + word (8 * 0) = src from BitVec.add_zero _]
  refine argument_words fun i hi => quad_words (o := o) (w := words m src) (fun f mem => ?_) i hi
  refine holds f ?_
  rw [quad, zero] at mem
  exact mem

/-- The two vector moves write the second half last. -/
theorem copied_halves {q : Memory} {o : Nat}
    (holds : ∀ f ∈ (o + 16, 8, readLE m (src + 16) 8) :: (o + 24, 8, readLE m (src + 24) 8) ::
      (o, 8, readLE m src 8) :: (o + 8, 8, readLE m (src + 8) 8) :: l,
      readLE q (sp + word f.1) f.2.1 = f.2.2) :
    ShaReply.argument q (sp + word o) 32 = ShaReply.argument m src 32 := by
  refine copied_bytes fun f mem => holds f ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- A vector store writes two words of the frame. -/
theorem putWords {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (base, code)) (off : Nat) (avoid : Avoid l [(off, 16)] top)
    (fits : Within [(off, 16)] area)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area
      ((off, 8, w) :: (off + 8, 8, w') :: l) cost q →
      (∀ a k, DisjointRead (sp + word off) 16 a k → readLE q a k = readLE m a k) →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 16 ≤ top := by decide) :
    UserSpan p.writable (sp + word off) 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m (sp + word off) w)
        (sp + word (off + 8)) w', fs⟩ post := by
  have shift (b : Nat) : sp + word off + word b = sp + word (off + b) := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _).symm
  have part (i : Nat) (le : i + 8 ≤ 16) :
      Avoid l [(off + i, 8)] top ∧ Within [(off + i, 8)] area := by
    refine ⟨fun q mem => ?_, fun r mem => ?_⟩
    · obtain ⟨le, gap⟩ := avoid q mem
      have gap := gap _ (List.mem_singleton_self _)
      refine ⟨le, fun r one => ?_⟩
      obtain rfl := List.mem_singleton.mp one
      dsimp only at gap ⊢
      omega
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨q, one, le, le'⟩ := fits _ (List.mem_singleton_self _)
    exact ⟨q, one, by dsimp only at le ⊢; omega, by dsimp only at le' ⊢; omega⟩
  have one := h.save (w := w) off 8 (part 0 (by decide)).1 (part 0 (by decide)).2
    (by dsimp only; omega) (Scan.read_eight _ _ _)
  have two := one.save (w := w') (off + 8) 8 (fun q mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨by dsimp only; omega, fun r one => ?_⟩
      obtain rfl := List.mem_singleton.mp one
      dsimp only
      omega
    exact (part 8 (by decide)).1 q mem) (part 8 (by decide)).2 (by dsimp only; omega)
    (Scan.read_eight _ _ _)
  refine ⟨user.write (h.frame.held.high h.frame.held.write inner), run _
    (two.forget fun q mem => ?_) (fun a k gap => ?_) (linked.now two.frame)⟩
  · simp only [List.mem_cons] at mem ⊢
    tauto
  have low := gap.storeField 0 8 (by decide)
  have high := gap.storeField 8 8 (by decide)
  rw [shift] at low high
  exact (high.read_store _ _).trans (low.read_store _ _)

/-- A vector store writes two words of the frame through computed addresses. -/
theorem putWordsAt {pc fs a a' : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (base, code)) (off : Nat) (at_ : a = sp + word off)
    (next : a' = sp + word (off + 8)) (avoid : Avoid l [(off, 16)] top)
    (fits : Within [(off, 16)] area)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area
      ((off, 8, w) :: (off + 8, 8, w') :: l) cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 16 ≤ top := by decide) :
    UserSpan p.writable a 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m a w) a' w', fs⟩ post := by
  subst at_ next
  exact putWords user h linked off avoid fits (fun q seat _ text => run q seat text) inner

/-- Run two vector moves from offset `i` of the frame to offset `o`. The facts
`a` and `b` tell the words at offset `i`. -/
macro "vec_move " run:ident user:ident seat:ident text:ident code:ident a:ident b:ident
    i:num o:num m:ident : tactic =>
  `(tactic|
    (x86_block $text
     simp only [zeroAdd, addZero, ($run).stack]
     rw [$a:ident, $b:ident]
     have entry := view $user (o := $i) (n := 16) ($seat).frame (by dsimp only; decide)
     refine ⟨by simpa using entry, putWordsAt $user $seat $code $o (by simp only [word]; bv_decide)
       (by simp only [word]; bv_decide) (of_decide_eq_true rfl) (by decide)
       fun $m $seat $text => ?_⟩))

end BtcLean.Impl.ISA.X86.Taproot
