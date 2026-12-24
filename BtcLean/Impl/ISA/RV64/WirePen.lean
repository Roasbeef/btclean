import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.RV64.WireSpot

/-!
  # The state behind btcd's wire writers on RV64

  Between two instructions blocks of a wire writer the same facts hold: the
  frame and the inputs are in place, the digest has absorbed the bytes written
  so far, and the buffer can be overwritten.

  Checked claims:
  * The facts survive every effect on the digest, the buffer and the frame.
  * A nested call gets the same facts for its own frame.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The facts at a memory `m` after the bytes `msg`. The routine may use `top`
bytes above its stack pointer. -/
structure Pen (p : Permissions) (H : GoHeap) (S : Spot) (top : Nat) (msg : List UInt8)
    (m : Memory) : Prop where
  /-- The stack area and the inputs. -/
  frame : GoFrame p H (S.area top) S.g S.I S.start m
  /-- The method table of the digest. -/
  table : writerAssert.Table p H m S.tab
  /-- The digest holds the message. -/
  sink : GoSink p H (S.area top) S.I S.d msg m
  /-- The buffer belongs to the writers. -/
  buf : GoOwned p H (S.area top) S.I S.b 8 m
  /-- The buffer is aligned. -/
  lined : S.b.toNat % 8 = 0
  /-- The buffer does not meet the digest. -/
  gap : DisjointRead S.b 8 S.d 120

variable {p : Permissions} {H : GoHeap} {S : Spot} {top cost k n : Nat} {msg out : List UInt8}
  {m heap : Memory} {rs : List (Word × Nat)}

/-- A range that a writer may change: a part of the digest, of the buffer or of
its stack area. -/
def Spot.Mine (S : Spot) (top : Nat) (r : Word × Nat) : Prop :=
  r = (S.d, 120) ∨ r = (S.b, 8) ∨ ∃ l, r.1 = S.sp + word l ∧ l + r.2 ≤ top

/-- The facts after an effect on the writer's own ranges. -/
theorem Pen.after (h : Pen p H S top msg m) (e : GoEffect p writerAssert H S.sp rs cost m heap)
    (mine : ∀ r ∈ rs, S.Mine top r) (stream : ShaStream.At heap S.d out) :
    Pen p H S top out heap where
  frame := h.frame.after e fun x mem r one => by
    obtain ⟨b, n⟩ := r
    rcases mine _ one with eq | eq | ⟨l, base, fits⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact h.sink.apart x mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact h.buf.apart x mem
    dsimp only at base fits
    subst base
    exact h.frame.spare fits x mem
  table := e.tables _ h.table
  sink := ⟨h.sink.toGoOwned.after e.grown, h.sink.aligned, stream⟩
  buf := h.buf.after e.grown
  lined := h.lined
  gap := h.gap

/-- The same facts with fewer bytes above the stack pointer. -/
theorem Pen.less (h : Pen p H S top msg m) (le : n ≤ top) : Pen p H S n msg m where
  frame := h.frame.enter le_rfl le
  table := h.table
  sink := h.sink.enter h.frame le_rfl le
  buf := h.buf.enter h.frame le_rfl le
  lined := h.lined
  gap := h.gap

/-- The facts for a frame of `k` bytes. -/
theorem Pen.push (h : Pen p H S top msg m) (deep : k ≤ S.depth) (even : k % 8 = 0)
    (fits : n ≤ k + top) : Pen p H (S.push k) n msg m where
  frame := h.frame.callee (by change k + (S.depth - k) ≤ S.depth; omega) fits even
  table := h.table
  sink := ⟨h.sink.toGoOwned.callee h.frame (by change k + (S.depth - k) ≤ S.depth; omega) fits,
    h.sink.aligned, h.sink.stream⟩
  buf := h.buf.callee h.frame (by change k + (S.depth - k) ≤ S.depth; omega) fits
  lined := h.lined
  gap := h.gap

/-- The stack pointer above a frame. -/
theorem Spot.pop (S : Spot) (k : Nat) : S.sp = (S.push k).sp + word k :=
  (BitVec.sub_add_cancel _ _).symm

/-- The goroutine has room for the stated depth. -/
theorem Pen.guard (h : Pen p H S top msg m) {x : Word}
    (pos : S.sp.toNat < x.toNat + S.depth) : (readLE m (S.g + 16) 8).toNat < x.toNat := by
  have bound := h.frame.bound
  rw [← h.frame.read h.frame.guard.2.2] at bound
  change _ + S.depth ≤ S.sp.toNat at bound
  omega

end BtcLean.Impl.ISA.RV64.Wire
