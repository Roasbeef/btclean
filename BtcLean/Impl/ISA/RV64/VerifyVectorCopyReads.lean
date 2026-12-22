import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopyReads
import BtcLean.Impl.ISA.RV64.VerifyVectorCopied

/-!
  # The vector ends after copying the digest

  Checked claims:
  * The caller sees the reduced stack and the exact source end.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {signature key : List UInt8} {ptr address array fresh : Word} {u : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable {n : Nat}

/-- After the bulk copy the stack end still points at the
third header and the local allocation retains its true limit. -/
theorem Copied.vectorEnds (run : Copied ptr address array fresh signature key out u)
    (done : VectorHashed signature key ptr address array fresh out) :
    readLE u.mem (sp + 64) 8 = headers 4 + 48 ∧
    readLE u.mem (child sp + 832) 8 = reader 20 + 20 := by
  obtain ⟨rfl, _, same⟩ := run.kept
  have gap : DisjointRead (headers 4 + 48) 24 (sp + 64) 8 := away (by decide)
  constructor
  · rw [same.read (keepLow (VerifySequenceFixture.kept (a := sp + 64) (n := 8) (by decide))),
      reservedFrame _ _ gap, clearedFrame _ _ gap]
    exact readLE_store64 ..
  rw [run.read (keepLow (VerifySequenceFixture.kept (a := child sp + 832) (n := 8) (by decide)))
    (away (by decide)) (away (by decide))]
  exact done.2.2.1.1.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
