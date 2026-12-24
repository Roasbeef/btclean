import BtcLean.Impl.ISA.X86.FrameMove

/-!
  # A Go routine copies a record inside its frame on x86-64

  A large record moves from one place of a frame to another in steps of 16 bytes.
  The compiler emits a loop for the first part and separate moves for the rest.
  This module states what one step adds, so that a proof needs no list of all
  copied words.

  Checked claims:
  * One vector move copies two further words and keeps the source.
  * The known words of the frame outside the target stay known.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The first `k` pairs of words at offset `dst` are those that `m0` has at
offset `src`. The source has 288 bytes and is still the same. -/
structure Copied (sp : Word) (src dst : Nat) (m0 m : Memory) (k : Nat) : Prop where
  /-- The copied words. -/
  done : ∀ i < 2 * k, readLE m (sp + word (dst + 8 * i)) 8 = readLE m0 (sp + word (src + 8 * i)) 8
  /-- The source. -/
  still : ∀ i < 36, readLE m (sp + word (src + 8 * i)) 8 = readLE m0 (sp + word (src + 8 * i)) 8

variable {p : Permissions} {H : GoHeap} {sp g a a' b w w' base : Word}
  {depth cost top src dst k : Nat} {I : Word → Prop} {start first m m0 : Memory} {l : Fields}
  {area : List (Nat × Nat)} {code : Array (BitVec 8)} {post : State → Prop}

/-- Nothing is copied at first. -/
theorem Copied.zero : Copied sp src dst m0 m0 0 := ⟨fun _ no => by omega, fun _ _ => rfl⟩

/-- One vector load and store copy the next two words. -/
theorem Copied.move {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (c : Copied sp src dst m0 m k) (linked : Linked p I start (base, code))
    (avoid : Avoid l [(dst + 16 * k, 16)] top) (fits : Within [(dst + 16 * k, 16)] area)
    (bound : k < 18 ∧ src + 288 ≤ top ∧ dst + 288 ≤ top ∧ (src + 288 ≤ dst ∨ dst + 288 ≤ src))
    (from_ : b = sp + word (src + 16 * k)) (at_ : a = sp + word (dst + 16 * k))
    (next : a' = sp + word (dst + 16 * k + 8)) (low : w = readLE m (sp + word (src + 16 * k)) 8)
    (high : w' = readLE m (sp + word (src + 16 * k + 8)) 8)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost q →
      Copied sp src dst m0 q (k + 1) → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.readable b 16 ∧ UserSpan p.writable a 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m a w) a' w', fs⟩ post := by
  subst from_ at_ next
  obtain ⟨small, inSrc, inDst, apart⟩ := bound
  have frame := h.frame
  refine ⟨user.read (frame.held.high frame.held.read (by dsimp only; omega)), ?_⟩
  refine putWords user h linked (dst + 16 * k) avoid fits (fun q seat same text => ?_) (by omega)
  have keep {off : Nat} (gap : off + 8 ≤ dst + 16 * k ∨ dst + 16 * k + 16 ≤ off)
      (inner : off + 8 ≤ top) : readLE q (sp + word off) 8 = readLE m (sp + word off) 8 :=
    same _ _ (frame.clear (by omega) (by dsimp only; omega) (by dsimp only; omega))
  refine run q (seat.forget fun _ mem => .tail _ (.tail _ mem))
    ⟨fun i hi => ?_, fun i hi => ?_⟩ text
  · rcases (by omega : i < 2 * k ∨ i = 2 * k ∨ i = 2 * k + 1) with old | rfl | rfl
    · exact (keep (.inl (by omega)) (by omega)).trans (c.done i old)
    · have new := seat.holds (dst + 16 * k, 8, w) (.head _)
      dsimp only at new
      rw [show 8 * (2 * k) = 16 * k by omega, new, low]
      have := c.still (2 * k) (by omega)
      rwa [show 8 * (2 * k) = 16 * k by omega] at this
    have new := seat.holds (dst + 16 * k + 8, 8, w') (.tail _ (.head _))
    dsimp only at new
    rw [show dst + 8 * (2 * k + 1) = dst + 16 * k + 8 by omega, new, high]
    have := c.still (2 * k + 1) (by omega)
    rwa [show src + 8 * (2 * k + 1) = src + 16 * k + 8 by omega] at this ⊢
  exact (keep (by omega) (by omega)).trans (c.still i hi)

end BtcLean.Impl.ISA.X86.Taproot
