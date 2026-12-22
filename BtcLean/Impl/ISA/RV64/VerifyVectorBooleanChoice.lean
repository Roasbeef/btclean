import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanChoice
import BtcLean.Impl.ISA.RV64.VerifyVectorEqualPairStack

/-!
  # Selecting the comparison result with a nullable signature

  Checked claims:
  * The equality bit determines the result length and allocation branch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {v t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The result of the actual digest comparison determines the
static source, the saved length and the allocation branch. -/
theorem VectorAfterPair.choose {ctx : LoopFrame}
    (h : VectorAfterPair hash signature key ptr address array s ctx)
    (size : hash.length = 20) (arrayEq : array = headers 4) :
    ∃ t, Choice (decide (Hash160.hash160 key = hash)) s t := by
  subst array
  obtain ⟨pc, decision, _, _, _, state⟩ := h
  obtain ⟨_, dst, _, regs⟩ := state.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  have bit : s.regs 8 = booleanLength (decide (Hash160.hash160 key = hash)) := by
    simpa only [booleanLength, decide_eq_true_eq] using decision
  obtain ⟨mapped, ex⟩ := state.image.interpreter size
  obtain ⟨v, path, site, slot, source, keep, first, mem⟩ :=
    selectBoolean (array := headers 4) mapped ex head bit state.store.header
  rw [← pc] at path
  have loaded := state.image.trace path
  obtain ⟨t, more, target, len, dest, obj, same, second, changed⟩ :=
    clearBoolean (loaded.interpreter size).1 ex ((first.1 2 (by decide)).trans top)
      slot source (loaded.boolean size _)
  rw [← site] at more
  refine ⟨t, path.trans more, target, len, dest, obj, same.trans (keep.trans bit),
    first.trans second, ?_, ?_⟩
  · rw [changed, mem]
  rw [changed, clearedBoolean]
  exact readLE_store64 ..

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
