import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupEqualRead
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualEntry

/-!
  # Dispatching OP_EQUALVERIFY with the original caller still live

  The four-item stack is full. The linked comparison handler
  consumes the third non-push operation charge and sees the
  digest and commitment as disjoint 20-byte operands.

  Checked claims:
  * The reader and jump table lead to EvalScript +3342.
  * The original flags, both return frames and saved stack survive.
  * The actual four-item stack remains outside the backup region.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open Core.SequencePool (Earlier)

variable {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {call result ended checked target : State} [supplied : Core.CallerMemory (BitVec 64)]

/-- The dispatch starts at this particular completed literal push
and ends at the selected comparison handler. -/
def FromLiteral (hash signature key : List UInt8) (ptr address : Word)
    (checked target : State) : Prop :=
  let items := hashItems ptr address (Core.SequencePool.payload 2) signature key ++
    [(Core.SequencePool.payload 3, hash)]
  ∃ next entry, EqualLoop hash (Core.SequencePool.headers 4) items checked next ∧
    EqualAt hash (Core.SequencePool.headers 4) items next entry target

/-- A single checked read and dispatch connect the reached literal
to the real 20-byte comparison operands on the same invocation. -/
theorem LiteralPath.equal (h : LiteralPath flags hash signature key ptr address s ended checked)
    (pushed : PushedCommitment hash signature key ptr address (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result checked)
    (size : hash.length = 20) :
    ∃ target, FromLiteral hash signature key ptr address checked target ∧
      AtEqualVerify hash signature key ptr address (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result target ∧
      Original flags signature key s target.mem ∧
      MainStack permissions reserved target.mem sp (Core.SequencePool.headers 4) 4
        (hashItems ptr address (Core.SequencePool.payload 2) signature key ++
          [(Core.SequencePool.payload 3, hash)]) := by
  obtain ⟨earlier, ⟨_, _, _, _, step⟩, original, _⟩ := h
  obtain ⟨next, loop⟩ := step.advance size
  obtain ⟨entry, read, keep⟩ := readEqual loop size
  obtain ⟨target, handler⟩ := (read.preserved loop size).dispatch size
  have contents := handler.stack.storage.1
  have digest : Output.Holds target.mem (Core.SequencePool.headers 4 + 48)
      (Core.SequencePool.payload 2)
      (Core.SequencePool.payload 2 + word (Hash160.hash160 key).length)
      (Hash160.hash160 key) := contents 2 (by simp [hashItems])
  have literal : Output.Holds target.mem (Core.SequencePool.headers 4 + 72)
      (Core.SequencePool.payload 3) (Core.SequencePool.payload 3 + word hash.length) hash :=
    contents 3 (by simp [hashItems])
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  rw [size, show word 20 = 20 from rfl] at literal
  have allItems := earlier.append (by simp [hashItems]) (size.le.trans (by decide : 20 ≤ 520))
  exact ⟨target, ⟨next, entry, loop, handler⟩,
    ⟨⟨checked, next, entry, pushed, loop, handler⟩, handler.pc, digest, literal,
    (pushed.pair size).2.2⟩, original.after (keep.trans (LiteralKeeps.charge handler.mem)),
    mainFour allItems rfl handler.stack⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
