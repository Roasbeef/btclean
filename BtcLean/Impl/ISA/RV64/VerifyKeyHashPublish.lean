import BtcLean.Impl.ISA.RV64.VerifyKeyHashTail
import BtcLean.Impl.ISA.RV64.EvalHashStorage

/-!
  # Publishing the digest buffer on RV64 Core

  The opcode is reloaded after the library call. The checked
  branch chain reaches SHA-256 with the result vector full.

  Checked claims:
  * The digest capacity and length are 20 and every byte is zero.
  * The saved OP_HASH160 selects the SHA-256 setup block.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live readable writable)
open Core.SequencePool (reader)
open Eval.Hash (filled published retained)
open Eval.Payload.Sequence (protect protectSpan)
open Tokenizer (word)
open VerifySequenceFixture (kept)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back : State}

/-- The checked caller writes the final pointer, chooses the SHA-256
setup and keeps the selected key slot and caller registers. -/
def Published (t out back u : State) (array : Word) : Prop :=
  CheckedTrace permissions back u ∧ u.pc = coreRV64EvalScriptBase + 12938 ∧
    u.regs 2 = child sp ∧ u.regs 20 = array + 48 ∧ Eval.Dup.LoopRegs t.regs u.regs ∧
    u.mem = published out.mem (child sp) (reader 20) ∧
    Core.Output.Header u.mem (child sp + 816) (reader 20) (reader 20 + 20) (reader 20 + 20) ∧
    (∀ i : Nat, i < 20 → u.mem (reader 20 + word i) = 0) ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript u.mem ∧
    TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The saved opcode survives the complete fill. The caller writes
the live end and selects the start of the SHA-256 context setup. -/
theorem BufferAt.publish (acquired : BufferAt sig hash signature key ptr address array fresh
    t call out start) (tail : Tail out back) : ∃ u, Published t out back u array := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, slot, _, _, loop, space,
    _, _, _, op, _, _, exec⟩ := acquired
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, pc, _, top, last, keyPtr,
    keptRegs, mem, image⟩ := tail
  have gap := space.apart (protectSpan (kept (a := child sp) (n := 1744) (by decide)))
  have saved : readLE back.mem (back.regs 2 + 204) 4 = 169 := by
    rw [top, mem]
    exact (Eval.Hash.savedOp out.mem gap).trans op
  obtain ⟨u, path, target, topSlot, regs, done⟩ :=
    Eval.Hash.publish (r := back.regs) image exec
      (by rw [top]; exact readable (by decide))
      (by rw [top]; exact writable (by decide) (by decide)) (by rw [top]; decide) saved
  rw [← pc] at path
  rw [top, last, mem] at done
  have effect : u.mem = published out.mem (child sp) (reader 20) := done
  refine ⟨u, path, target, (regs 2 (by decide)).trans top, topSlot.trans (keyPtr.trans slot),
    fun j hj => (regs j hj).trans ((keptRegs j hj).trans (loop j hj)), effect,
    ?_, ?_, path.mapped image exec.2, exec⟩
  · rw [effect]
    exact Eval.Hash.header _ gap
  rw [effect]
  exact Eval.Hash.zero _ gap

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
