import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckSig
import BtcLean.Impl.ISA.RV64.VerifyVectorPass

/-!
  # Reading CHECKSIG above a nullable signature

  Checked claims:
  * The final opcode supplies the original two headers to the signature selector.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {z v u t : State}
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Reading the final byte after the comparison charges CHECKSIG
and reaches its actual handler with both original items. -/
theorem VectorEqualSuccess.enter {ctx : LoopFrame}
    (h : VectorEqualSuccess hash signature key ptr address array t v ctx)
    (size : hash.length = 20) :
    CheckedArrives permissions v
      (fun z => VectorEntered hash [(ptr, signature), (address, key)] array 4 4
        (0x10000 + 25) 172 2240 z ctx) := by
  obtain ⟨_, pc, state⟩ := h
  have suffix : Core.ScriptRange v.mem (0x10000 + 24) (0x10000 + 25) [172] :=
    (state.image.suffix size).drop (k := 1) (by decide)
  obtain ⟨u, path, site, mem, next⟩ := state.advance pc size (by decide) suffix
  rw [← mem] at suffix
  obtain ⟨z, steps, entry⟩ :=
    next.enter site size suffix (by decide) rfl (by decide) (by decide)
      (by unfold Eval.CopiesOpcode; decide) (by decide) (fun _ => access (by decide))
  rw [show Eval.opcodeOffset 172 3 = 2240 from by decide +kernel] at entry
  exact ⟨z, path.trans steps, entry⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
