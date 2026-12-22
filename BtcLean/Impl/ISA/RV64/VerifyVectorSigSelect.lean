import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigSelect
import BtcLean.Impl.ISA.RV64.VerifyVectorEqualEntry

/-!
  # The CHECKSIG selector with a nullable signature

  Checked claims:
  * The checked selector locates the two input headers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {t : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two headers in a reached CHECKSIG state supply both
the original stack base and the length required by the selector. -/
theorem VectorEntered.selectSig {ctx : LoopFrame}
    (h : VectorEntered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172
      2240 s ctx)
    (size : hash.length = 20) :
    CheckedArrives permissions s (fun t =>
      t.pc = coreRV64EvalScriptBase + 7310 ∧ t.regs 6 = array ∧ t.regs 15 = 48 ∧
      t.regs 20 = 0xaaaaaaaaaaaaaaab ∧ LoopRegs s.regs t.regs ∧ t.mem = s.mem) := by
  obtain ⟨pc, _, _, _, _, state⟩ := h
  obtain ⟨_, dst, _, regs⟩ := state.regs
  obtain ⟨text, exec⟩ := state.image.interpreter size
  have path := KeyHash.selectSig text exec (regs.1.2.2.2.1.trans dst) state.store.header.1
    state.store.header.2.1 (state.image.factor size)
  rw [← pc] at path
  exact path

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
