import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualPairStack
import BtcLean.Impl.ISA.RV64.VerifyVectorEqualRemoved
import BtcLean.Impl.ISA.RV64.EvalInitialPop

/-!
  # The original two entries after EQUALVERIFY

  Checked claims:
  * The two releases leave the signature slot, key and reusable reader in place.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open Core.SequencePool (reader)
variable {hash signature key : List UInt8} {ptr address array : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After the two deletes, the original unlocking pair is the
whole active stack. Core still has the decision and the reader
points at the final CHECKSIG opcode. -/
def VectorAfterPair (hash signature key : List UInt8) (ptr address array : Word) (t : State)
    (ctx : LoopFrame := plainLoop) : Prop :=
  t.pc = coreRV64EvalScriptBase + 6270 ∧
  t.regs 8 = (if Hash160.hash160 key = hash then 1 else 0) ∧
  t.regs 20 = 0xaaaaaaaaaaaaaaab ∧
  readLE t.mem (child sp + 204) 4 = 136 ∧
  Core.Output.Header t.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
  VectorActive hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) t ctx

/-- The two releases change only the caller's stack end. The
caller retains both original entries and the reusable reader. -/
theorem PairRemoved.afterVectors {ctx : LoopFrame} (run : PairRemoved array s t)
    (seen : VectorCompared hash signature key ptr address array s ctx)
    (preserve : ∀ r, ctx.caller r s.mem → ctx.caller r t.mem) :
    VectorAfterPair hash signature key ptr address array t ctx := by
  obtain ⟨⟨u, first, second⟩, pc, bit, regs, mem⟩ := run
  obtain ⟨_, matchBit, _, _, inv, code, empty, state⟩ := seen
  have image := second.image (first.image state.image)
  have gap : DisjointRead (sp + 64) 8 (child sp) 1744 := away (by decide)
  have frame : Framed s.mem t.mem (sp + 64) 8 := mem.symm ▸ poppedFrame
  have readerGap := gap.field 312 24 (by decide)
  have ready : Core.Output.Header t.mem (child sp + 312) (reader 20) (reader 20)
      (reader 20 + 20) :=
    empty.after fun i hi => frame _ _ (readerGap.field i 8 hi)
  have preserved := state.preserved (t := ⟨t.pc, t.regs, s.mem⟩) rfl regs.1
  obtain ⟨r, dst, obj, caller, loop⟩ := preserved.caller
  refine ⟨pc, bit.trans matchBit, regs.2.trans inv,
    (frame _ _ (gap.field 204 4 (by decide))).trans code, ready,
    image, state.control.after (fun i hi _ => frame _ _ (gap.field i 8 (by omega))),
    preserved.baseVersion, ⟨r, dst, obj, preserve r caller, loop⟩,
    (frame _ _ (gap.field 208 8 (by decide))).trans state.current,
    ⟨_, ready⟩, ?_⟩
  let rest := [(payload 2, Hash160.hash160 key), (payload 3, hash)]
  refine Eval.Payload.Initial.Slots.pop (rest := rest) state.store (by simp) ?_ ?_
  · rw [mem]
    exact state.store.header.setFinish (array + 48)
  exact fun _ _ _ awayFromLive => frame _ _ (awayFromLive _ _ (ctx.span (by decide)))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
