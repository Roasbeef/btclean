import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualEntry
import BtcLean.Impl.ISA.RV64.VerifyVectorReadOpcode
import BtcLean.Impl.ISA.RV64.VerifyVectorDispatch
import BtcLean.Impl.ISA.RV64.VerifyVectorNext

/-!
  # The EQUALVERIFY dispatch with a nullable signature

  Checked claims:
  * The reader and dispatcher reach the exact opcode handler with the same vector stack.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {hash : List UInt8} {array : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word} {op : UInt8} {tail : List UInt8}
variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At a counted operation the reader leaves no immediate data.
The decoded byte is present both on the frame and in the dispatch
registers, and the cursor already points past it. -/
def VectorEntered (hash : List UInt8) (items : Items) (array : Word) (position count : Nat)
    (cursor : Word) (op : UInt8) (offset : Word) (u : State)
    (ctx : LoopFrame := plainLoop) : Prop :=
  u.pc = coreRV64EvalScriptBase + offset ∧
  u.regs 11 = word op.toNat ∧ u.regs 12 = word op.toNat ∧
  readLE u.mem (child sp + 204) 4 = word op.toNat ∧
  Core.Output.Header u.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
  VectorActive hash items array position count cursor u ctx

/-- Reading and dispatching one enabled, counted opcode preserves
the occupied stack and transfers to the computed handler. -/
theorem VectorActive.enter (state : VectorActive hash items array position count cursor s ctx)
    (pc : s.pc = coreRV64EvalScriptBase + 372) (size : hash.length = 20)
    (view : Core.ScriptRange s.mem cursor (0x10000 + 25) (op :: tail))
    (low : 0x10000 ≤ cursor.toNat)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, tail))
    (high : 96 < op.toNat) (normal : op.toNat ≠ 171)
    (copy : Eval.CopiesOpcode op count) (limit : count ≤ 201)
    (rd : op.toNat - 79 ≤ 107 → DataAccess permissions.readable
      (coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    CheckedArrives permissions s (fun u => VectorEntered hash items array position (count + 1)
      (cursor + 1) op (Eval.opcodeOffset op count) u ctx) := by
  obtain ⟨_, t, path, _, step, site, ok, code, empty, after⟩ :=
    state.read pc size view low parse
  obtain ⟨u, run, ready⟩ := after.dispatch site size ok code empty high normal copy limit rd
  exact ⟨u, (path.tail step).trans run, ready⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
