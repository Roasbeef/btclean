import BtcLean.Impl.ISA.X86.VerifyZeroKeyCallerFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockPushCommitment

/-!
  # Separate digest and commitment vectors above the empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The third and fourth slots have distinct backing storage and exact 20-byte data.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

variable {checked : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same hash calls, publication, script read and checked
insertion lead to the depth-four continuation. -/
def ZeroKeyCommitment (hash signature : List UInt8) (array fresh : Word)
    (call result checked : State) : Prop :=
  let items := hashItems (signatureSlot signature) 0 fresh signature []
  array = Core.SequencePool.headers 4 ∧ Earlier live items ∧
    ∃ ended loop ready placed, ZeroKeyHashComplete hash signature array fresh
      call result ended ∧ ZeroKeyAtCommitment hash signature array fresh ended loop ∧
      ZeroKeyLiteralPlaced hash array items loop ready placed checked

/-- The operands at slots two and three have separate allocations.
Their contents are the public key hash and the selected commitment. -/
theorem ZeroKeyCommitment.pair
    (run : ZeroKeyCommitment hash signature array fresh call result checked)
    (size : hash.length = 20) :
    Core.Output.Holds checked.mem (array + 48) fresh (fresh + 20) (Hash160.hash160 []) ∧
    Core.Output.Holds checked.mem (array + 72) (Core.SequencePool.payload 3)
      (Core.SequencePool.payload 3 + 20) hash ∧
    DisjointRead fresh 20 (Core.SequencePool.payload 3) 20 := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := run
  obtain ⟨contents, owned, _⟩ := h.stack.storage
  have digest : Core.Output.Holds checked.mem (array + 48) fresh
      (fresh + word (Hash160.hash160 []).length) (Hash160.hash160 []) :=
    contents 2 (by simp [hashItems])
  have literal : Core.Output.Holds checked.mem (array + 72) (Core.SequencePool.payload 3)
      (Core.SequencePool.payload 3 + word hash.length) hash := contents 3 (by simp [hashItems])
  have apart := (owned.tail.tail.head
    (by rw [Hash160.hash160_length]; decide)).apart
      (itemSpan owned.tail.tail.tail (show (Core.SequencePool.payload 3, hash) ∈
        [(Core.SequencePool.payload 3, hash)] from .head _) (by omega))
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  rw [size, show word 20 = 20 from rfl] at literal
  rw [Hash160.hash160_length, size] at apart
  exact ⟨digest, literal, apart⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
