import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The frame of a running DoubleHashRaw on x86-64

  DoubleHashRaw saves the frame pointer of its caller, its closure and its
  digest. Its frame has 104 bytes and ends at the return address. The words
  above hold the result for the caller. This module states which of these facts
  hold between two calls of the routine.

  Checked claims:
  * Every library call keeps the saved words.
-/

namespace BtcLean.Impl.ISA.X86.HashDriver

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The bytes that DoubleHashRaw may write: its frame, and the result and
argument slots of its caller. The return address lies between them. -/
def area (sp : Word) : List (Word × Nat) := [(sp, 104), (sp + 112, 40)]

/-- The inputs lie outside these bytes. -/
theorem area_spare {p : Permissions} {H : GoHeap} {sp g : Word} {depth : Nat} {I : Word → Prop}
    {start m : Memory} (f : GoFrame p H ⟨sp, depth, 152⟩ g I start m) :
    ∀ x, I x → Outside (area sp) x := by
  intro x mem r inside
  simp only [area, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · simpa [word] using f.spare (l := 0) (n := 104) (by dsimp only; omega) x mem
  exact f.spare (l := 112) (n := 40) (by dsimp only; omega) x mem

/-- The state of the frame at `sp` between two calls. The digest at `ptr` was
allocated after the memory `first`. -/
structure Seat (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link base closure ptr : Word) (cost : Nat) (m : Memory) : Prop where
  /-- The frame is available, and the inputs are unchanged. -/
  frame : GoFrame p H ⟨sp, depth, 152⟩ g I start m
  /-- Only the frame, the runtime and new objects have changed. -/
  effect : GoEffect p writerAssert H sp (area sp) cost first m
  /-- The return address. -/
  back : readLE m (sp + word 104) 8 = link
  /-- The saved frame pointer. -/
  bp : readLE m (sp + word 96) 8 = base
  /-- The saved closure. -/
  arg : readLE m (sp + word 144) 8 = closure
  /-- The saved digest. -/
  obj : readLE m (sp + word 88) 8 = ptr
  /-- The digest is an object of the routine. -/
  owned : GoOwned p H ⟨sp, depth, 152⟩ I ptr 120 m
  /-- It is aligned. -/
  aligned : ptr.toNat % 8 = 0
  /-- It was free at the start. -/
  free : ∀ i, i < 120 → ¬H.live first (ptr + word i)
  /-- The cache of the assertion is valid. -/
  cached : writerAssert.Cached p H m

namespace Seat

variable {p : Permissions} {H : GoHeap} {sp g : Word} {depth : Nat} {I : Word → Prop}
  {start first m heap : Memory} {link base closure ptr : Word} {cost more slots : Nat}

/-- A call that may write the lowest words of the frame and the digest keeps
all facts. -/
theorem after (h : Seat p H sp g depth I start first link base closure ptr cost m)
    (e : GoEffect p writerAssert H sp [(ptr, 120), (sp, slots)] more m heap)
    (low : slots ≤ 88) :
    Seat p H sp g depth I start first link base closure ptr (cost + more) heap := by
  have wide : GoEffect p writerAssert H sp ((ptr, 120) :: area sp) more m heap :=
    e.mono fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩
  have slot {off : Nat} (gap : 88 ≤ off) (fits : off + 8 ≤ 152) :
      readLE heap (sp + word off) 8 = readLE m (sp + word off) 8 := by
    refine e.read (h.frame.slot (off := off) fits) fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (h.owned.frame h.frame (off := off) fits).flip
    simpa [word] using
      h.frame.clear (off := off) (l := 0) (n := slots) (by omega) fits (by dsimp only; omega)
  exact {
    frame := h.frame.after wide fun x mem r inside => by
      simp only [area, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl
      · exact h.owned.apart x mem
      · simpa [word] using h.frame.spare (l := 0) (n := 104) (by dsimp only; omega) x mem
      exact h.frame.spare (l := 112) (n := 40) (by dsimp only; omega) x mem
    effect := h.effect.absorb h.free wide
    back := (slot (off := 104) (by decide) (by decide)).trans h.back
    bp := (slot (off := 96) (by decide) (by decide)).trans h.bp
    arg := (slot (off := 144) (by decide) (by decide)).trans h.arg
    obj := (slot (off := 88) (by decide) (by decide)).trans h.obj
    owned := h.owned.after e.grown
    aligned := h.aligned
    free := h.free
    cached := e.cached h.cached }

end Seat

end BtcLean.Impl.ISA.X86.HashDriver
