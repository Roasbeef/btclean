import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopyFrame
import BtcLean.Impl.ISA.RV64.VerifyVectorLive

/-!
  # The resolved move for the digest replacement

  Checked claims:
  * The saved code and GOT word identify the linked copy routine.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex)

set_option maxRecDepth 65536

open VerifySequenceFixture (kept)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s out : State}
open BtcLean.Impl.ISA.SpendImages
variable {k : Nat} {keep : Word → Prop}

private theorem across (ro : Span (fun x => ¬permissions.writable x) a₀ k)
    (path : CheckedTrace permissions s t) : readLE t.mem a₀ k = readLE s.mem a₀ k := by
  have frame : Tokenizer.Keeps (fun x => ¬permissions.writable x) s.mem t.mem :=
    fun _ h => path.frame h
  exact frame.read ro

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The live memmove entry and its resolved target survive both
scripts up to the handler and all four hash calls. -/
theorem VectorHandlerHistory.move
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) : Memmove.Resolved permissions 0 0x5300 out.mem := by
  obtain ⟨mapped, ex⟩ :=
    origin.code size .memmove (imageIndex coreRV64MemmovePLTBase) rfl (by decide +kernel)
  obtain ⟨_, _, _, frame, _, _, _, _, _, _, sub, keep, first, step, after⟩ := origin
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  obtain ⟨⟨_, _, read, value, bit⟩, _, _, slot, safe, _⟩ :=
    library (sig := sig) small 20 (by decide)
  have dup := duplicateRead step ((kept (by decide)).mono sub) readonlyMove
    (away (by decide))
  refine ⟨mapped, ex, read, ?_, bit⟩
  exact (frame coreRV64MemmoveSlot 8 (away (by decide)) (away (by decide))).trans
    ((across readonlyMove after).trans (dup.trans ((across readonlyMove first).trans
      ((keep _ _ ⟨slot, away (by decide), safe⟩).trans value))))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
