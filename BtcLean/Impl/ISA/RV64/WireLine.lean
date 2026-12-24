import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.WireSpot

/-!
  # A serializer at work on RV64

  The code that serializes a transaction for DoubleHashRaw holds an io.Writer.
  Its concrete value is a SHA-256 digest. At every instruction the frame and
  the inputs are in place, and the digest has absorbed the bytes written so
  far.

  Checked claims:
  * The facts survive every effect that spares the inputs.
  * A nested call gets the same facts for its own frame.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The facts at a memory `m` after the bytes `msg`. The routine may use `top`
bytes above its stack pointer. -/
structure Line (p : Permissions) (H : GoHeap) (S : Spot) (top : Nat) (msg : List UInt8)
    (m : Memory) : Prop where
  /-- The stack area and the inputs. -/
  frame : GoFrame p H (S.area top) S.g S.I S.start m
  /-- The method table of the digest. -/
  table : writerAssert.Table p H m S.tab
  /-- The digest holds the message. -/
  sink : GoSink p H (S.area top) S.I S.d msg m

variable {p : Permissions} {H : GoHeap} {S : Spot} {top cost k n : Nat} {msg out : List UInt8}
  {m heap : Memory} {rs : List (Word × Nat)}

/-- The facts after an effect that spares the inputs. -/
theorem Line.after (h : Line p H S top msg m) (e : GoEffect p writerAssert H S.sp rs cost m heap)
    (spare : ∀ r ∈ rs, ∀ x, S.I x → r.2 ≤ (x - r.1).toNat) (stream : ShaStream.At heap S.d out) :
    Line p H S top out heap where
  frame := h.frame.after e fun x mem r one => spare r one x mem
  table := e.tables _ h.table
  sink := ⟨h.sink.toGoOwned.after e.grown, h.sink.aligned, stream⟩

/-- The same facts with fewer bytes above the stack pointer. -/
theorem Line.less (h : Line p H S top msg m) (le : n ≤ top) : Line p H S n msg m where
  frame := h.frame.enter le_rfl le
  table := h.table
  sink := h.sink.enter h.frame le_rfl le

/-- The facts for a frame of `k` bytes. -/
theorem Line.push (h : Line p H S top msg m) (deep : k ≤ S.depth) (even : k % 8 = 0)
    (fits : n ≤ k + top) : Line p H (S.push k) n msg m where
  frame := h.frame.callee (by change k + (S.depth - k) ≤ S.depth; omega) fits even
  table := h.table
  sink := ⟨h.sink.toGoOwned.callee h.frame (by change k + (S.depth - k) ≤ S.depth; omega) fits,
    h.sink.aligned, h.sink.stream⟩

/-- The stack pointer above a frame. -/
theorem Spot.pop (S : Spot) (k : Nat) : S.sp = (S.push k).sp + word k :=
  (BitVec.sub_add_cancel _ _).symm

/-- The goroutine has room for the stated depth. -/
theorem Line.guard (h : Line p H S top msg m) {x : Word}
    (pos : S.sp.toNat < x.toNat + S.depth) : (readLE m (S.g + 16) 8).toNat < x.toNat := by
  have bound := h.frame.bound
  rw [← h.frame.read h.frame.guard.2.2] at bound
  change _ + S.depth ≤ S.sp.toNat at bound
  omega

end BtcLean.Impl.ISA.RV64.Wire
