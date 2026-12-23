import BtcLean.Impl.ISA.RV64.VerifyZeroKeyInverse
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPop

/-!
  # Consuming the empty copy after the HASH160 return

  Checked claims:
  * The null header determines the source-free pop.
  * The original signature and empty key leave slot two free.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp)
open VerifySequenceFixture (imageIndex access)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open VerifySequenceFixture (kept)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.StackItems (prior)
open VerifySequencePool (atDelete)
open Eval.Dup (LoopRegs)
open VerifySequencePool (permissions)
open VerifySequenceFixture (kept)
open Core.SequencePool (headers Reserved)

/-- The pop updates the stack end and rejoins the capacity test
with the new end still in the saved register. -/
def EmptyDropped (array : Word) (out back : State) : Prop :=
  CheckedTrace permissions out back ∧ back.pc = coreRV64EvalScriptBase + 1852 ∧
  back.regs 8 = array + 48 ∧ LoopRegs out.regs back.regs ∧ back.mem = popped out.mem array

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached null key and its original signature leave the next
free payload position at two in the four-header array. -/
theorem EmptyHistory.reserve
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    array = headers 4 ∧ fresh = 0 ∧ key = [] ∧ VerifySequencePool.index out.mem = 2 ∧
    Reserved 2 (retained ptr address array signature key) := by
  obtain ⟨_, _, _, _, earlier, arr, addr, empty, mark, _⟩ := origin
  refine ⟨arr, addr, empty, mark, ?_⟩
  rw [arr]
  exact ((earlier sa kb).reserve (by decide : 20 ≤ 520)).array (by decide : 4 ≤ 2000)

/-- After the actual digest return the caller drops the null third
slot and skips the delete call without losing the loop registers. -/
theorem VectorHashed.dropEmpty (done : VectorHashed signature key ptr address array fresh out)
    (handler : EmptyHistory sig hash signature key ptr address array fresh out) :
    ∃ back, EmptyDropped array out back := by
  have stackReg := handler.stack
  obtain ⟨_, _, _, _, _, _, rfl, _, _⟩ := handler
  obtain ⟨pc, _, _, _, image, ex, r, dst, stack⟩ := done
  obtain ⟨contents, _, slots⟩ := stack.contents
  have head := stack.header
  rw [dst] at head
  have third := contents.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at third
  have aligned : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  obtain ⟨back, path, target, endPtr, loop, effect⟩ :=
    popNull image ex stackReg head slots.1.2.1 aligned third.1.1
  rw [← pc] at path
  exact ⟨back, path, target, endPtr, loop, effect⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
