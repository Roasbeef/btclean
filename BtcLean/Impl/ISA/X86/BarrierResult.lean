import BtcLean.Impl.ISA.X86.Flushed

/-!
  # Both linked Go write-barrier stubs on x86-64

  The request size comes from the instructions of the selected stub.
  The unsigned capacity test determines whether to invoke the flush
  wrapper. Only the oversized case requires a runtime response.

  Checked claims:
  * Each stub reaches the common helper with its own request size.
  * From either stub the caller receives the current cursor if the
    request fits and the first slot after a flush otherwise. The
    helper advances the cursor and preserves live disjoint reads.
-/

namespace BtcLean.Impl.ISA.X86.Barrier

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (Buffer selected request first)

set_option maxRecDepth 8192

/-- Address of the linked two- or three-word entry. -/
def entry (three : Bool) : Word :=
  if three then btcdAMD64GCWriteBarrier3Base else btcdAMD64GCWriteBarrier2Base

/-- The linked bytes at the selected entry. -/
def stub (three : Bool) : Array (BitVec 8) :=
  if three then btcdAMD64GCWriteBarrier3 else btcdAMD64GCWriteBarrier2

variable {r : Nat → Word} {m : Memory} {machine p start limit fs : Word}
  {live : Word → Prop} {respond : State → Option State}

/-- The selected stub installs the requested byte count and jumps
to the common reservation routine. -/
theorem enter (three : Bool) (f : Flags) (image : Mapped (entry three) (stub three) m) :
    Reaches ⟨entry three, r, f, m, fs⟩
      ⟨btcdAMD64GCWriteBarrierBase, put r 11 (request three), f, m, fs⟩ := by
  cases three
  · exact enterTwo f image
  · exact enterThree f image

/-- Either entry returns the selected address and advances the
buffer cursor, using the flush contract only if the current space
does not suffice for the number of slots requested. -/
theorem returns (three : Bool) (f : Flags) (image : Mapped (entry three) (stub three) m)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 4) - 8) 128 btcdAMD64GCWriteBarrierBase
      btcdAMD64GCWriteBarrier.size)
    (cursorCode : Apart (p + 0x2550) btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 4) - 8) 128 (r 14) machine p start limit)
    (slot : Apart (p + 0x2550) (r 4) 8)
    (nowrap : start.toNat + (request three).toNat < 2 ^ 64)
    (room : (first p).toNat + (request three).toNat ≤ limit.toNat)
    (wrapper : Mapped btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI m)
    (safe : DisjointRead (frame (r 4) - 8) 128 btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI.size)
    (code : Span live btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size)
    (stack : Span live (frame (r 4)) 128)
    (runtime : limit.toNat < start.toNat + (request three).toNat →
      Runtime respond live ⟨entry three, r, f, m, fs⟩
        (frame (r 4) - 8) (r 14) machine p start limit) :
    Run (FlushCall respond) ⟨entry three, r, f, m, fs⟩
      (Returned live (put r 11 (request three)) m p (selected three p start limit) fs) := by
  let t := put r 11 (request three)
  have path := enter (r := r) (fs := fs) three f image
  apply WithCalls.prepend (Through.native path)
  unfold selected
  split
  · rename_i fits
    have fast := reserve (r := t) (fs := fs) f mapped (aboveLink textSafe)
      cursorCode buf.above slot fits
    apply WithCalls.map (run_of_finishes fast)
    rintro u ⟨ret, seg, memory, regs⟩
    unfold Returned
    rw [memory, regs]
    refine ⟨ret, seg, rfl, rfl, lo, hi, ?_, readLE_store64 .., ?_⟩
    · intro i lt notStack notResult
      simp only [t, put_apply]
      grind only
    · intro addr n _ safe apart
      exact (apart.read_store _ _).trans (framed t m _ _ (aboveLink safe))
  · rename_i no
    have full := Nat.lt_of_not_le no
    apply afterFlush (r := t) f mapped textSafe cursorCode buf slot nowrap full room
      wrapper safe code stack
    intro s steps
    exact runtime full s (path.trans steps)

end BtcLean.Impl.ISA.X86.Barrier
