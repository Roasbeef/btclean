import BtcLean.Impl.ISA.X86.VerifyNullEqualOperand
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupEqualEntry

/-!
  # The linked OP_EQUALVERIFY entry with a null signature

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The literal and digest reach the comparison instruction under the submitted flags.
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
def NullFromLiteral (hash key : List UInt8)
    (checked target : State) : Prop :=
  let items := hashItems 0 keySlot (Core.SequencePool.payload 2) [] key ++
    [(Core.SequencePool.payload 3, hash)]
  ∃ next entry, NullEqualLoop hash (Core.SequencePool.headers 4) items checked next ∧
    NullEqualAt hash (Core.SequencePool.headers 4) items next entry target

/-- A single checked read and dispatch connect the reached literal
to the real 20-byte comparison operands on the same invocation. -/
theorem NullLiteralPath.equal (h : NullLiteralPath flags hash key s ended checked)
    (pushed : NullCommitment hash key (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result checked)
    (size : hash.length = 20) :
    ∃ target, NullFromLiteral hash key checked target ∧
      AtNullEqualVerify hash key (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result target ∧
      NullOriginal flags key s target.mem ∧
      ItemStack permissions reserved target.mem sp (Core.SequencePool.headers 4) 4
        (hashItems 0 keySlot (Core.SequencePool.payload 2) [] key ++
          [(Core.SequencePool.payload 3, hash)]) := by
  obtain ⟨earlier, ⟨_, _, _, _, step⟩, original, _⟩ := h
  obtain ⟨next, loop⟩ := step.advance size
  obtain ⟨entry, read, keep⟩ := readNullEqual loop size
  obtain ⟨target, handler⟩ := (preservedNullRead read loop size).dispatch size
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
    nullMainFour allItems rfl handler.stack⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
