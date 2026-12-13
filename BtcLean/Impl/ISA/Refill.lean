import BtcLean.Impl.ISA.Barrier
import BtcLean.Impl.ISA.RuntimeData

/-!
  # Memory across a Go barrier buffer flush

  The processor's buffer starts just after the cursor and limit.
  The external response may change runtime-private storage. The
  protected ranges include the spill area, the reservation code
  and any caller data still needed at the continuation.

  Checked claims:
  * The pointer chain and the bounds stay outside a subframe.
  * A reset cursor, the same processor and the same end pointer
    suffice to resume the lookup.
  * The caller retains every protected read outside the helper's
    frame and the processor's cursor word.
-/

namespace BtcLean.Impl.ISA.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (Keeps)

/-- The start of the pointer array immediately after next and end. -/
def first (p : Word) : Word := p + 0x2560

/-- The flush returns on the same processor and resets its cursor
without changing the buffer limit. The runtime must leave the
caller's designated live bytes unchanged. -/
def Refilled (live : Word → Prop) (g machine p limit : Word) (m out : Memory) : Prop :=
  Keeps live m out ∧ readLE out (g + 48) 8 = machine ∧
    readLE out (machine + 208) 8 = p ∧ readLE out (p + 0x2550) 8 = first p ∧
    readLE out (p + 0x2558) 8 = limit

/-- Only live bytes beyond the helper frame and cursor word are protected. -/
def Preserved (live : Word → Prop) (bottom : Word) (size : Nat)
    (p : Word) (m out : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead bottom size a n →
    Apart (p + 0x2550) a n → readLE out a n = readLE m a n

variable {g machine p start limit sp : Word} {size : Nat}
  {m saved out : Memory} {live : Word → Prop}

/-- A buffer separated from the whole frame is also separate from
the subframe above the x86-64 return slot. -/
theorem Buffer.above (buf : Buffer m (sp - 8) 128 g machine p start limit) :
    Buffer m sp 120 g machine p start limit := by
  have sub : ∀ a, DisjointRead (sp - 8) 128 a 8 → DisjointRead sp 120 a 8 := by
    intro b h
    have safe := h.storeField 8 120 (by decide)
    rwa [show sp - 8 + BitVec.ofNat 64 8 = sp from BitVec.sub_add_cancel _ _] at safe
  exact ⟨buf.thread, buf.proc, buf.next, buf.stop, sub _ buf.threadSafe, sub _ buf.procSafe,
    sub _ buf.nextSafe, sub _ buf.stopSafe⟩

/-- A reset preserves the four field locations and restores the initial cursor. -/
theorem Refilled.buffer (response : Refilled live g machine p limit saved out)
    (buf : Buffer m sp size g machine p start limit) :
    Buffer out sp size g machine p (first p) limit :=
  ⟨response.2.1, response.2.2.1, response.2.2.2.1, response.2.2.2.2,
    buf.threadSafe, buf.procSafe, buf.nextSafe, buf.stopSafe⟩

/-- Each complete word of the caller's live frame survives the flush. -/
theorem frameWord (keep : Keeps live m out) (stack : Span live sp size)
    (off : Word) (fit : off.toNat + 8 ≤ size) :
    readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
  have safe := stack.field off.toNat 8 fit
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at safe
  exact keep.read safe

/-- Stack saves, the flush response and the final cursor update together
preserve every live read outside the two written regions. -/
theorem preserved (writes : Framed m saved sp size) (keep : Keeps live saved out)
    (p value : Word) :
    Preserved live sp size p m (store64 out (p + 0x2550) value) :=
  fun a n safe frame cursor =>
    (cursor.read_store _ _).trans ((keep.read safe).trans (writes a n frame))

/-- The stubs request either two or three pointer slots. -/
def request (three : Bool) : Word := if three then 24 else 16

/-- The current address is used when the request fits. Otherwise
the first slot becomes available after the flush. -/
def selected (three : Bool) (p start limit : Word) : Word :=
  if start.toNat + (request three).toNat ≤ limit.toNat then start else first p

/-- If the original buffer has room for one request, the selected
range lies between its first slot and its exclusive limit. -/
theorem selected_range (three : Bool) (beginAt : (first p).toNat ≤ start.toNat)
    (room : (first p).toNat + (request three).toNat ≤ limit.toNat) :
    (first p).toNat ≤ (selected three p start limit).toNat ∧
      (selected three p start limit).toNat + (request three).toNat ≤ limit.toNat := by
  unfold selected
  split <;> constructor <;> omega

end BtcLean.Impl.ISA.Barrier
