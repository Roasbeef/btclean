import BtcLean.Impl.ISA.Refill
import BtcLean.Impl.ISA.Spill

/-!
  # Caller memory across a write barrier

  The flush preserves a larger region than the whole reservation.
  In particular the runtime must preserve the helper's own stack
  saves, whereas the caller may only rely on memory outside them.

  Checked claims:
  * The call and the following stores preserve protected caller bytes.
  * The filled slots contain the requested words, and the processor
    cursor points immediately past them.
-/

namespace BtcLean.Impl.ISA.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Impl.ISA.Scan (Framed)

/-- A private range fits in the address space and excludes caller data. -/
def Private (protect : Word → Prop) (a : Word) (n : Nat) : Prop :=
  Span (fun p => ¬protect p) a n

/-- The protected caller bytes are live during a flush. They exclude
the helper's frame, the processor cursor and the selected buffer slots. -/
structure Area (protect live : Word → Prop) (sp : Word) (size : Nat)
    (p ptr : Word) (n : Nat) : Prop where
  /-- The flush contract includes all protected caller bytes. -/
  cover : ∀ a, protect a → live a
  /-- The helper may spill in its own frame. -/
  stack : Private protect sp size
  /-- The cursor is private to the runtime. -/
  cursor : Private protect (p + 0x2550) 8
  /-- The granted slots belong to the runtime. -/
  slots : Private protect ptr n
  /-- Filling the reservation cannot overwrite the cursor. -/
  separate : DisjointRead ptr n (p + 0x2550) 8

/-- The cursor has advanced past all the requested words and each slot
holds the corresponding value. -/
def Recorded (m : Memory) (p ptr : Word) (xs : List Word) : Prop :=
  readLE m (p + 0x2550) 8 = ptr + word (8 * xs.length) ∧
  ∀ i (hi : i < xs.length), readLE m (ptr + word (8 * i)) 8 = xs[i]

variable {protect live : Word → Prop} {sp p ptr a b : Word} {size n k : Nat}
  {m out : Memory} {xs : List Word}

/-- A caller read misses any private range. -/
theorem Private.apart (own : Private protect a n) (safe : Span protect b k) :
    DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have same := own.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a,
    BitVec.sub_add_cancel] at same
  exact same (safe.2 i hi)

private theorem single (h : protect a) : Span protect a 1 := by
  refine ⟨by have := a.isLt; omega, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  simpa using h

/-- A barrier return preserves each protected caller byte. -/
theorem Area.keeps (area : Area protect live sp size p ptr n)
    (same : Preserved live sp size p m out) : Keeps protect m out := by
  intro b hb
  have eq := same b 1 (single (area.cover b hb))
    (area.stack.apart (single hb)) (area.cursor.apart (single hb))
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Writes in a private area leave each protected caller byte intact. -/
theorem Private.keeps (own : Private protect a n) (frame : Framed m out a n) :
    Keeps protect m out := by
  intro b hb
  have eq := frame b 1 (own.apart (single hb))
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The stores after a reservation change only the selected slots. -/
theorem filled (ptr : Word) (m : Memory) (xs : List Word) :
    Framed m (Spill.save ptr 0 m xs) ptr (8 * xs.length) := by
  have frame := Spill.framed ptr 0 m xs
  rwa [show ptr + word 0 = ptr from BitVec.add_zero _] at frame

/-- The caller writes the requested words in order, leaving the
updated cursor and all protected bytes intact. -/
theorem Area.fill (area : Area protect live sp size p ptr (8 * xs.length))
    (same : Keeps protect m out)
    (cursor : readLE out (p + 0x2550) 8 = ptr + word (8 * xs.length)) :
    Keeps protect m (Spill.save ptr 0 out xs) ∧
      Recorded (Spill.save ptr 0 out xs) p ptr xs := by
  have frame := filled ptr out xs
  have keep := area.slots.keeps frame
  refine ⟨fun b hb => (keep b hb).trans (same b hb),
    (frame _ _ area.separate).trans cursor, ?_⟩
  intro i hi
  have fit := area.slots.1
  simpa only [Nat.zero_add] using Spill.read ptr 0 out xs (by omega) i hi

/-- Stores within a protected caller range preserve the cursor and
the contents of the selected slots. -/
theorem Recorded.framed (recorded : Recorded m p ptr xs)
    (area : Area protect live sp size p ptr (8 * xs.length))
    (safe : Span protect a n) (frame : Framed m out a n) :
    Recorded out p ptr xs := by
  refine ⟨(frame _ _ (area.cursor.apart safe).flip).trans recorded.1, ?_⟩
  intro i hi
  exact (frame _ _ ((area.slots.apart safe).flip.field (8 * i) 8 (by omega))).trans
    (recorded.2 i hi)

end BtcLean.Impl.ISA.Barrier
