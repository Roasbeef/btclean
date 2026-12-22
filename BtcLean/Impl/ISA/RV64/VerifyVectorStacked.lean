import BtcLean.Impl.ISA.RV64.VerifyKeyHashStacked
import BtcLean.Impl.ISA.RV64.VerifyVectorThird

/-!
  # The digest replaces the duplicate key

  Checked claims:
  * Three valid vectors with a possibly null first slot reach the interpreter depth check.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open VerifySequenceFixture (live)
variable {signature key : List UInt8} {ptr address array fresh : Word} {x u t : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (withItems withRegion restrictFresh)

/-- The digest occupies the third slot, the signature and key
are unchanged and the entire array is still owned by the caller. -/
theorem Copied.vectorAppend (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) (done : VectorHashed signature key ptr address array fresh out) :
    Eval.Payload.Initial.Entries permissions live t.mem array 4
      [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)] := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨holds, own, slots⟩ := run.vectorEarlier back done
  have item := run.third back
  obtain ⟨_, _, alloc, _⟩ := run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space, _⟩ := alloc
  let items := [(ptr, signature), (address, key)]
  have sized : Core.Heap.Fresh (withRegion (withItems live items) (headers 4) 96)
      permissions.readable permissions.writable 0 0 (payload 2) (Hash160.hash160 key).length := by
    rw [Hash160.hash160_length]
    exact restrictFresh space fun x h => h.imp_left (Core.StackItems.mono (fun _ hh => .inl hh))
  refine ⟨holds.append (Core.StackItems.headersOfReads fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) ?_, own.appendWithArray (by rw [Hash160.hash160_length]; decide)
    slots sized⟩
  rw [Hash160.hash160_length]
  exact item

/-- The checked return from HASH160 includes the linked copy,
the local deallocation and the complete stack at the depth test. -/
def VectorStacked (ptr address array fresh : Word) (signature key : List UInt8)
    (out t : State) : Prop :=
  (∃ u, Copied ptr address array fresh signature key out u ∧ Released u t) ∧
  t.pc = coreRV64EvalScriptBase + 460 ∧ LoopRegs out.regs t.regs ∧
  Core.Output.Header t.mem (sp + 56) array (array + 72) (array + 96) ∧
  Eval.Payload.Initial.Entries permissions live t.mem array 4
    [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]

/-- Each copy followed by its source release reaches the stack
check with the original signature, key and their new digest. -/
theorem Copied.vectorStacked (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) (done : VectorHashed signature key ptr address array fresh out) :
    VectorStacked ptr address array fresh signature key out t := by
  refine ⟨⟨u, run, back⟩, back.effect.1, ?_, run.vectorHeader back done, run.vectorAppend back done⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, loop, _⟩ := run
  exact fun j hj => (back.effect.2.1 j hj).trans (loop j hj)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
