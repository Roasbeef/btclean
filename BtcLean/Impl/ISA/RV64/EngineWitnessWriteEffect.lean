import BtcLean.Impl.ISA.RV64.EngineWitnessWriteReply

/-!
  # Caller reads after the RV64 Write response

  The scratch, three spills and receiver lie in the lower stack.
  The saved link between them is protected separately.

  Checked claims:
  * The response retains the five IV words, writes both counts
    and buffers the actual SHA-256 output in the receiver.
  * Reads outside the scratch, slots and receiver survive,
    including the saved link at the wrapper's stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

/-- The last byte of the receiver immediately precedes the outer link. -/
def writeSize : Nat := methodScratch + 168

/-- All writes end before the Hash160 caller's frame. -/
theorem WriteCall.frame (call : WriteCall key t w) (scratch : Memory) :
    Framed w.mem (writeEffect scratch w) 0x7000 writeSize := by
  intro x n away
  have low : DisjointRead 0x7000 (methodScratch + 40) x n :=
    fun j hj => (show methodScratch + 40 ≤ writeSize by decide).trans (away j hj)
  have high : DisjointRead (w.regs 10) 104 x n := by
    rw [call.ctx]
    exact away.storeField (methodScratch + 64) 104 (by unfold writeSize; omega)
  rw [writeEffect, call.top]
  exact (methodHeap_frame _ _ _ _ _ (.inl rfl) _ _ low).trans
    (Ripemd.write_framed _ _ _ _ _ _ high)

/-- The first saved link lies between scratch and argument slots. -/
theorem WriteCall.linkAfter (call : WriteCall key t w) (scratch : Memory) :
    readLE (writeEffect scratch w) methodBase 8 = btcdRV64Hash160Base + 222 := by
  have saved := call.saved
  rw [call.top] at saved
  rw [writeEffect, call.top]
  have low : DisjointRead 0x7000 methodScratch methodBase 8 :=
    separate (by decide) (by decide) (by decide)
  have high : DisjointRead (methodBase + 8) 24 methodBase 8 :=
    separate (by decide) (by decide) (by decide)
  rw [methodHeap_keep _ _ _ _ _ low high]
  apply Eq.trans _ saved
  apply Ripemd.write_framed
  rw [call.ctx]
  exact separate (by decide) (by decide) (by decide)

/-- The receiver, input and byte count occupy the caller's three argument slots. -/
theorem WriteCall.spills (call : WriteCall key t w) (scratch : Memory) :
    SliceAt (writeEffect scratch w) (w.regs 2 + 8) (w.regs 10) (w.regs 11) (w.regs 12) := by
  apply methodHeap_spills
  rw [call.top]
  exact separate (by decide) (by decide) (by decide)

/-- The receiver has the original IV, two counts of 32 and the complete
SHA-256 result in its pending block. No unoccupied bytes are required. -/
theorem WriteCall.buffered (call : WriteCall key t w) (scratch : Memory) :
    Ripemd.Buffered (writeEffect scratch w) (methodBase + 64) (Sha256.sha256 key.data) := by
  have data := call.init.write (len := w.regs 12)
    (by rw [Sha256.sha256_length]; exact call.size.1) (Sha256.sha256_length key.data) call.digest
  rw [writeEffect, call.top, ← call.ctx]
  apply data.after (methodHeap_frame _ _ _ _ _ (.inl rfl))
  rw [call.ctx]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
