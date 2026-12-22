import BtcLean.Impl.ISA.RV64.VerifyKeyHashText
import BtcLean.Impl.ISA.RV64.VerifyVectorDigest

/-!
  # Helper images for a vector-backed digest

  Checked claims:
  * All six helpers retain their code and executable permissions through the buffer fill.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex regs live)
open Eval.Hash (retained)
open Eval.Payload.Sequence (protectSpan)
open Tokenizer (word)
open VerifySequenceFixture (text)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Publishing the fill preserves all constructor and method images
loaded at the supplied hash entry. -/
theorem BufferAt.vectorHelpers {start : State → Prop} {u : State} (size : hash.length = 20)
    (buffer : BufferAt sig hash signature key ptr address array fresh t call out start)
    (h : VectorInput hash signature key ptr address array fresh t)
    (ready : Published t out back u array) : HashText u.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space,
    _, _, frame, _⟩ := buffer
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  have same {a image} (part : LoadedText permissions live
      (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172])))
      sp (regs 15) a image) (clear : DisjointRead 0x2000 4096 a image.size) :
      LoadedText permissions live u.mem sp (regs 15) a image := by
    refine ⟨?_, part.2⟩
    have loaded := h.maps part clear
    have apart := part.2.2.1.2.1.storeField 816 24 (by decide)
    obtain ⟨_, _, _, _, _, mem, _⟩ := ready
    rw [mem]
    intro i hi
    have fit : i + 1 ≤ image.size := hi
    have eq := retained space frame (protectSpan (part.2.2.2.field i 1 fit)) (apart.field i 1 fit)
    rw [readByte, readByte] at eq
    apply Eq.trans _ (loaded i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  refine ⟨same (text small .ripemd160Ctor (imageIndex coreRV64Ripemd160CtorBase)
      rfl (by decide +kernel)) ?_,
    same (text small .ripemd160Write (imageIndex coreRV64Ripemd160WriteBase)
      rfl (by decide +kernel)) ?_,
    same (text small .ripemd160Finalize (imageIndex coreRV64Ripemd160FinalizeBase)
      rfl (by decide +kernel)) ?_,
    same (text small .sha256Ctor (imageIndex coreRV64Sha256CtorBase) rfl (by decide +kernel)) ?_,
    same (text small .sha256Write (imageIndex coreRV64Sha256WriteBase) rfl (by decide +kernel)) ?_,
    same (text small .sha256Finalize (imageIndex coreRV64Sha256FinalizeBase)
      rfl (by decide +kernel)) ?_⟩
  all_goals exact Core.SplitScript.apart (by decide +kernel)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
