import BtcLean.Impl.ISA.RV64.EngineWitnessSumReply

/-!
  # The RV64 Sum response contains the selected key hash

  Checked claims:
  * Sum writes the 20-byte RIPEMD-160 digest of the pending
    SHA-256 message into the supplied result buffer.
  * The three argument spills and lower scratch leave these bytes
    and the saved link intact.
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

variable {v s out : State}

/-- The response fits within the stack through the end of the receiver. -/
theorem SumCall.frame (call : SumCall key v s) (scratch : Memory) :
    Framed s.mem (sumEffect scratch s) 0x7000 writeSize := by
  intro x n away
  have low : DisjointRead 0x7000 (methodScratch + 40) x n :=
    fun j hj => (show methodScratch + 40 ≤ writeSize by decide).trans (away j hj)
  have high : DisjointRead (s.regs 11) 20 x n := by
    rw [call.dest]
    exact away.storeField (methodScratch + 44) 20 (by unfold writeSize; omega)
  rw [sumEffect, call.top]
  exact (methodHeap_frame _ _ _ _ _ (.inr rfl) _ _ low).trans
    (Ripemd.sum_framed _ _ _ _ _ high)

/-- The wrapper's saved link is outside the spills, scratch and result. -/
theorem SumCall.linkAfter (call : SumCall key v s) (scratch : Memory) :
    readLE (sumEffect scratch s) methodBase 8 = readLE s.mem methodBase 8 := by
  rw [sumEffect, call.top]
  have low : DisjointRead 0x7000 methodScratch methodBase 8 :=
    separate (by decide) (by decide) (by decide)
  have high : DisjointRead (methodBase + 16) 24 methodBase 8 :=
    separate (by decide) (by decide) (by decide)
  rw [methodHeap_keep _ _ _ _ _ low high]
  apply Ripemd.sum_framed
  rw [call.dest]
  exact separate (by decide) (by decide) (by decide)

/-- The caller's slots hold the original empty destination slice. -/
theorem SumCall.spills (call : SumCall key v s) (scratch : Memory) :
    SliceAt (sumEffect scratch s) (s.regs 2 + 16) (s.regs 11) (s.regs 12) (s.regs 13) := by
  apply methodHeap_spills
  rw [call.top]
  exact separate (by decide) (by decide) (by decide)

/-- Every output byte is the RIPEMD-160 result on the whole SHA-256
digest of the original second push. -/
theorem SumCall.digest (call : SumCall key v s) (scratch : Memory)
    (j : Nat) (hj : j < (Ripemd160.ripemd160 (Sha256.sha256 key.data)).length) :
    sumEffect scratch s (s.regs 11 + word j) =
      (Ripemd160.ripemd160 (Sha256.sha256 key.data))[j].toBitVec := by
  have gap : DisjointRead 0x7000 (methodScratch + 40) (s.regs 11) 20 := by
    rw [call.dest]
    exact separate (by decide) (by decide) (by decide)
  rw [sumEffect, call.top]
  exact ((methodHeap_frame _ _ _ _ _ (.inr rfl)).byte gap
    (hj.trans_le (Ripemd160.ripemd160_length _).le)).trans (call.buffered.digest j hj)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
