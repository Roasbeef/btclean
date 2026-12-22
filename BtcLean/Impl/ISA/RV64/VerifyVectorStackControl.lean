import BtcLean.Impl.ISA.RV64.VerifyVectorStacked
import BtcLean.Impl.ISA.RV64.VerifyVectorControl

/-!
  # Control words after replacement

  Checked claims:
  * The digest stores preserve the cursor, flags and checker data.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

set_option maxRecDepth 65536

open VerifySequenceFixture (kept live)
variable {signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages

/-- The caller's live control words also survive the pop,
reallocation, memmove and release of the local vector. -/
theorem VectorStacked.control {flags : Word}
    (run : VectorStacked ptr address array fresh signature key out t)
    (ctrl : LoopData out.mem flags) : LoopData t.mem flags := by
  obtain ⟨u, copied, back⟩ := run.1
  apply ctrl.after
  intro i hi
  have upper : DisjointRead (sp + 64) 8 (child sp) 352 := away (by decide)
  have slot : DisjointRead (headers 4 + 48) 24 (child sp) 352 := away (by decide)
  have held : Span live (child sp) 352 := kept (by decide)
  exact copied.priorRead back (keepLow (held.field i 8 hi))
    (upper.field i 8 hi) (slot.field i 8 hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
