import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopDepth
import BtcLean.Impl.ISA.RV64.VerifyVectorPopActive

/-!
  # The depth check after the successful comparison

  Checked claims:
  * The measured depth check advances the interpreter with both original slots intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {v u : State}
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The successful comparison resumes the loop at the next-position
test with the selected input's two unlocking items. -/
theorem VectorActive.afterPop {ctx : LoopFrame}
    (state : VectorActive hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) u ctx)
    (pc : u.pc = coreRV64EvalScriptBase + 6442) (size : hash.length = 20)
    (inv : u.regs 20 = 0xaaaaaaaaaaaaaaab) :
    CheckedArrives permissions u (fun v =>
      v.pc = coreRV64EvalScriptBase + 508 ∧
      VectorActive hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) v ctx) := by
  obtain ⟨_, dst, _, regs⟩ := state.regs
  obtain ⟨_, _, _, _, _, first, last, _⟩ := state.control
  obtain ⟨mapped, ex⟩ := state.image.interpreter size
  obtain ⟨v, steps, loc, keep, mem⟩ :=
    checkPair mapped ex regs.1.1 (regs.1.2.2.2.1.trans dst) inv state.store.header first last
  rw [← pc] at steps
  exact ⟨v, steps, loc, state.preserved mem keep⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
