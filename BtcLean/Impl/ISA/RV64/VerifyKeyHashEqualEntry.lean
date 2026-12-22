import BtcLean.Impl.ISA.RV64.VerifyKeyHashDispatch
import BtcLean.Impl.ISA.RV64.VerifyKeyHashNext

/-!
  # Reach the RV64 Core equality handler from the selected scripts

  Both the state and the opcode come from the same run. The fetched
  jump table determines the handler address.

  Checked claims:
  * The fourth token reaches OP_EQUALVERIFY with both operands on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word}
  {op : UInt8} {tail : List UInt8}

variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At a counted operation the reader leaves no immediate data.
The decoded byte is present both on the frame and in the dispatch
registers, and the cursor already points past it. -/
def Entered (hash : List UInt8) (items : Items) (array : Word) (position count : Nat)
    (cursor : Word) (op : UInt8) (offset : Word) (u : State)
    (ctx : LoopFrame := plainLoop) : Prop :=
  u.pc = coreRV64EvalScriptBase + offset ∧
  u.regs 11 = word op.toNat ∧ u.regs 12 = word op.toNat ∧
  readLE u.mem (child sp + 204) 4 = word op.toNat ∧
  Core.Output.Header u.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
  Active hash items array position count cursor u ctx

/-- Reading and dispatching one enabled, counted opcode preserves
the occupied stack and transfers to the computed handler. -/
theorem Active.enter (state : Active hash items array position count cursor s ctx)
    (pc : s.pc = coreRV64EvalScriptBase + 372) (size : hash.length = 20)
    (view : Core.ScriptRange s.mem cursor (0x10000 + 25) (op :: tail))
    (low : 0x10000 ≤ cursor.toNat)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, tail))
    (high : 96 < op.toNat) (normal : op.toNat ≠ 171)
    (copy : Eval.CopiesOpcode op count) (limit : count ≤ 201)
    (rd : op.toNat - 79 ≤ 107 → DataAccess permissions.readable
      (coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    CheckedArrives permissions s (fun u => Entered hash items array position (count + 1)
      (cursor + 1) op (Eval.opcodeOffset op count) u ctx) := by
  obtain ⟨_, t, path, _, step, site, ok, code, empty, after⟩ :=
    state.read pc size view low parse
  obtain ⟨u, run, ready⟩ := after.dispatch site size ok code empty high normal copy limit rd
  exact ⟨u, (path.tail step).trans run, ready⟩

/-- The four-item stack reaches OP_EQUALVERIFY at the linked
handler after charging the third non-push opcode. -/
theorem PushedCommitment.equalEntry
    (run : PushedCommitment hash signature key ptr address array fresh out z)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    CheckedArrives permissions z (fun u => Entered hash (hashItems ptr address signature key hash)
      array 3 3 (0x10000 + 24) 136 1994 u) := by
  obtain ⟨t, path, site, _, state⟩ := run.next origin size
  obtain ⟨u, steps, entry⟩ :=
    state.enter site size (state.image.suffix size) (by decide) rfl (by decide) (by decide)
      (by unfold Eval.CopiesOpcode; decide) (by decide) (fun _ => access (by decide))
  rw [show Eval.opcodeOffset 136 2 = 1994 from by decide +kernel] at entry
  exact ⟨u, path.trans steps, entry⟩

/-- Each selected unlocking pair reaches the equality handler
with its own key digest and the actual locking commitment, for
every scratch choice made by the four hash calls. -/
theorem equalEntry {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array fresh _ out =>
        ∃ z, PushedCommitment hash signature.data key.data ptr address array fresh out z ∧
          CheckedArrives permissions z (fun u => Entered hash
            (hashItems ptr address signature.data key.data hash) array 3 3 (0x10000 + 24)
            136 1994 u)) := by
  apply HashThrough.continueWith (pushCommitment seq pk size)
  rintro ptr address array fresh _ out _ origin ⟨z, push⟩
  exact ⟨z, push, push.equalEntry origin size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
