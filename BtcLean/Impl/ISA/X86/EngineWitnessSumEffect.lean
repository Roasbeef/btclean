import BtcLean.Impl.ISA.X86.EngineWitnessSumReply

/-!
  # Effect of the x86-64 RIPEMD-160 Sum service

  Checked claims:
  * The concrete reply preserves the actual caller link and frames.
  * It returns twenty bytes equal to RIPEMD-160 of the SHA-256 bytes
    loaded into the received state.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.Scan (Framed)
variable {s : State}

/-- The private scratch, argument slots and output slice all
precede the wrapper's saved base pointer. -/
theorem SumCall.frame (call : SumCall key v s) (scratch : Memory) :
    Framed s.mem (sumEffect scratch s) 0x7000 writeSize := by
  intro x n away
  have low : DisjointRead 0x7000 (shaScratch methodBase + 40) x n :=
    fun j hj => (show shaScratch methodBase + 40 ≤ writeSize by decide).trans (away j hj)
  have high : DisjointRead (s.regs 3) 20 x n := by
    rw [call.dest]
    exact away.storeField (shaScratch methodBase + 44) 20 (by unfold writeSize; omega)
  rw [sumEffect, call.top]
  exact (methodHeap_frame _ _ _ _ _ (.inr rfl) _ _ low).trans
    (Ripemd.sum_framed _ _ _ _ _ high)

/-- The method leaves its return link intact between the lower
stack and the spill area. -/
theorem SumCall.linkAfter (call : SumCall key v s) (scratch : Memory) :
    readLE (sumEffect scratch s) (s.regs 4) 8 = btcdAMD64Ripemd160Base + 187 := by
  have link := call.link
  rw [call.top] at link
  rw [sumEffect, call.top, methodHeap_link _ _ _ _ _ (.inr rfl)]
  exact (Ripemd.sum_framed _ _ _ _ _ (by
    rw [call.dest]; exact separate (by decide) (by decide) (by decide))).trans link

/-- Sum spills all three destination slice words starting at SP+16. -/
theorem SumCall.spills (call : SumCall key v s) (scratch : Memory) :
    SliceAt (sumEffect scratch s) (s.regs 4 + 16) (s.regs 3) (s.regs 1) (s.regs 7) := by
  rw [sumEffect, call.top]
  exact methodHeap_spills _ _ _ _ _ (.inr rfl)

/-- Each result byte equals the independent digest of the selected
key, even after the spills and callee writes to the lower stack. -/
theorem SumCall.digest (call : SumCall key v s) (scratch : Memory)
    (j : Nat) (hj : j < (Ripemd160.ripemd160 (Sha256.sha256 key.data)).length) :
    sumEffect scratch s (s.regs 3 + word j) =
      (Ripemd160.ripemd160 (Sha256.sha256 key.data))[j].toBitVec := by
  have gap : DisjointRead 0x7000 (shaScratch methodBase + 40) (s.regs 3) 20 := by
    rw [call.dest]
    exact separate (by decide) (by decide) (by decide)
  rw [sumEffect, call.top]
  exact ((methodHeap_frame _ _ _ _ _ (.inr rfl)).byte gap
    (hj.trans_le (Ripemd160.ripemd160_length _).le)).trans (call.buffered.digest j hj)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
