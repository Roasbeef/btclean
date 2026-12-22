import BtcLean.Impl.ISA.RV64.VerifyKeyHashOrigin
import BtcLean.Impl.ISA.RV64.VerifyVectorReturned

/-!
  # Following the same call through both hash functions

  Checked claims:
  * The loop registers and reads outside the receivers agree with this handler entry.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s a : State} {fourth : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- A reached Write preserves the loop registers and all reads
outside the temporary region and the digest allocation. -/
theorem VectorWriting.origin
    (entry : VectorWriting sig hash signature key ptr address array fresh x start) :
    ∃ s, start s ∧
      LoopRegs s.regs x.regs ∧ HashFrame s.mem x.mem := by
  obtain ⟨s, call, ret, back, prep, ctor, done, before, init, _, mem, same⟩ := entry.prior
  obtain ⟨ready, enter, _⟩ := before
  obtain ⟨buffer, _, published, _⟩ := ready
  obtain ⟨prior, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clear, _⟩ := buffer
  obtain ⟨_, _, _, _, held, built, _⟩ := published
  obtain ⟨_, _, _, _, _, _, _, liveRegs, _, writes, _⟩ := enter
  obtain ⟨_, _, _, _, _, preserved, effect, _⟩ := init
  refine ⟨s, prior, ?_, ?_⟩
  · intro j hj
    refine (same j ?_).trans ((preserved j ?_).trans ((liveRegs j hj).trans (held j hj)))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega
  intro a n gap dst
  have localGap : DisjointRead (child sp + 816) 24 a n := gap.storeField 2448 24 (by decide)
  rw [mem, effect, constructed_frame _ _ _ (gap.storeField 1600 1488 (by decide)),
    writes _ _ (gap.storeField 2984 104 (by decide)), built,
    Eval.Hash.outside ret.mem localGap dst]
  exact clear a n localGap

/-- The complete path from the first SHA call through RIPEMD-160
Finalize preserves all the loop registers. -/
theorem VectorRipemdFinalizing.loop
    (run : VectorRipemdFinalizing sig hash signature key ptr address array
    fresh one two three x z v w u t start) (fourth : Memory) :
    LoopRegs x.regs (ripemdFinalized fourth t).regs := by
  obtain ⟨write, _, _, callFin, _⟩ := run
  obtain ⟨entered, init, _, _, callWrite, _⟩ := write
  obtain ⟨sha, _, _, ctor, _⟩ := entered
  obtain ⟨_, _, _, _, _, abi, _⟩ := init
  intro j hj
  have keep : j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega
  unfold ripemdFinalized
  rw [(returned_abi ..).2 j keep, callFin j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)]
  unfold ripemdWritten
  rw [(returned_abi ..).2 j keep, callWrite j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega), abi j keep,
    ctor j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)]
  unfold afterFinalize
  rw [(returned_abi ..).2 j keep, sha.saved j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)]
  exact (returned_abi ..).2 j keep

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
