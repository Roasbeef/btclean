import BtcLean.Impl.ISA.RV64.VerifyKeyHashWritten
import BtcLean.Impl.ISA.RV64.VerifyVectorWrite

/-!
  # Calling Write with the selected key

  Checked claims:
  * The SHA-256 receiver contains the selected key after the method returns.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x y : State}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- With any callee scratch, Write produces exactly the buffered
key and leaves the digest vector and interpreter text intact. -/
theorem VectorWriting.buffer
    (entry : VectorWriting sig hash signature key ptr address array fresh x start)
    (scratch : Memory) :
    let y := afterWrite scratch x
    Core.Sha.Buffered y.mem receiver key ∧
    Core.Output.Header y.mem (child sp + 816) (reader 20) (reader 20 + 20) (reader 20 + 20) ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript y.mem ∧ HashText y.mem := by
  have frame := writeFrame entry.context scratch
  refine ⟨?_, entry.result.after ?_, framedText frame entry.image entry.exec,
    entry.helpers.framed frame⟩
  · have bound : key.length < 2 ^ 64 := by have := entry.input.2.2.2.1; omega
    have write := Core.Sha.written entry.initial entry.length bound entry.item.2
    simp only [afterWrite, returned, entry.context, entry.data]
    exact write.after (scratchFrame _ _) (away (by decide))
  intro i hi
  have low : DisjointRead 0x7000 scratchSize (child sp + 816) 24 := away (by decide)
  have high : DisjointRead receiver 104 (child sp + 816) 24 := away (by decide)
  exact writeRead entry.context scratch (low.field i 8 hi) (high.field i 8 hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
