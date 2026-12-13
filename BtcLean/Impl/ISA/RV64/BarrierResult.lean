import BtcLean.Impl.ISA.RV64.Flushed

/-!
  # Both linked Go write-barrier stubs on RV64

  The request size comes from the instructions of the selected stub.
  The unsigned capacity test determines whether to invoke the flush
  wrapper. Only the oversized case requires a runtime response.

  Checked claims:
  * Each stub reaches the common helper with its own request size.
  * From either stub the caller receives the current cursor if the
    request fits and the first slot after a flush otherwise. The
    helper advances the cursor and preserves live disjoint reads.
-/

namespace BtcLean.Impl.ISA.RV64.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.WriteBarrier (frame readSaved)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (Buffer selected request first)

set_option maxRecDepth 8192

/-- Address of the linked two- or three-word entry. -/
def entry (three : Bool) : Word :=
  if three then btcdRV64GCWriteBarrier3Base else btcdRV64GCWriteBarrier2Base

/-- The linked bytes at the selected entry. -/
def stub (three : Bool) : Array (BitVec 8) :=
  if three then btcdRV64GCWriteBarrier3 else btcdRV64GCWriteBarrier2

variable {r : Nat → Word} {m : Memory} {machine p start limit : Word}
  {live : Word → Prop} {respond : State → Option State}

/-- The selected stub installs the requested byte count and jumps
to the common reservation routine. -/
theorem enter (three : Bool) (image : Mapped (entry three) (stub three) m) :
    Reaches ⟨entry three, r, m⟩
      ⟨btcdRV64GCWriteBarrierBase, put r 24 (request three), m⟩ := by
  cases three
  · exact enterTwo image
  · exact enterThree image

/-- Either entry returns the selected address and advances the
buffer cursor, using the flush contract only if the current space
does not suffice for the number of slots requested. -/
theorem returns (three : Bool) (image : Mapped (entry three) (stub three) m)
    (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 2)) 216 btcdRV64GCWriteBarrierBase
      btcdRV64GCWriteBarrier.size)
    (cursorCode : Apart (p + 0x2550) btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 2)) 216 (r 27) machine p start limit)
    (aligned : r 1 &&& ~~~1 = r 1)
    (nowrap : start.toNat + (request three).toNat < 2 ^ 64)
    (room : (first p).toNat + (request three).toNat ≤ limit.toNat)
    (wrapper : Mapped btcdRV64WBFlushABIBase btcdRV64WBFlushABI m)
    (safe : DisjointRead (frame (r 2)) 216 btcdRV64WBFlushABIBase btcdRV64WBFlushABI.size)
    (code : Span live btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier.size)
    (stack : Span live (frame (r 2)) 216)
    (runtime : limit.toNat < start.toNat + (request three).toNat →
      Runtime respond live ⟨entry three, r, m⟩
        (frame (r 2)) (r 27) machine p start limit) :
    Run (FlushCall respond) ⟨entry three, r, m⟩
      (Returned live (put r 24 (request three)) m p (selected three p start limit)) := by
  let t := put r 24 (request three)
  have path := enter (r := r) three image
  apply WithCalls.prepend (Through.native path)
  unfold selected
  split
  · rename_i fits
    have fast := reserve (r := t) mapped textSafe cursorCode buf fits aligned
    apply WithCalls.map (run_of_finishes fast)
    rintro u ⟨ret, memory, regs⟩
    unfold Returned
    rw [memory, regs]
    refine ⟨ret, rfl, ?_, readLE_store64 .., ?_⟩
    · intro i pos lt notResult
      simp (config := { decide := true }) only [t, put_apply, ↓reduceIte]
      grind only
    · intro addr n _ safe apart
      exact (apart.read_store _ _).trans (readSaved (r := t) safe m)
  · rename_i no
    have full := Nat.lt_of_not_le no
    apply afterFlush (r := t) mapped textSafe cursorCode buf aligned nowrap full room
      wrapper safe code stack
    intro s steps
    exact runtime full s (path.trans steps)

end BtcLean.Impl.ISA.RV64.Barrier
