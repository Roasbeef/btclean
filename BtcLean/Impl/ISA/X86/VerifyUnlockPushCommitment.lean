import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralDepth

/-!
  # The x86-64 P2PKH stack before OP_EQUALVERIFY

  The linked push follows the hash calls on the same locking
  script. Equality of the two 20-byte strings is unrestricted.

  Checked claims:
  * The selected locking commitment and computed public key hash
    occupy the top two slots of the same four-item stack.
  * The checked depth test reaches +723 before the next opcode.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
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
def PushedCommitment (hash signature key : List UInt8) (ptr address array fresh : Word)
    (call result checked : State) : Prop :=
  let items := hashItems ptr address fresh signature key
  array = headers 4 ∧ Earlier live items ∧
    ∃ ended loop ready placed, HashComplete hash signature key ptr address array fresh
      call result ended ∧ AtCommitment hash signature key ptr address array fresh ended loop ∧
      LiteralPlaced hash array items loop ready placed checked

/-- The operands at slots two and three have separate allocations.
Their contents are the public key hash and the selected commitment. -/
theorem PushedCommitment.pair
    (run : PushedCommitment hash signature key ptr address array fresh call result checked)
    (size : hash.length = 20) :
    Core.Output.Holds checked.mem (array + 48) fresh (fresh + 20) (Hash160.hash160 key) ∧
    Core.Output.Holds checked.mem (array + 72) (payload 3) (payload 3 + 20) hash ∧
    DisjointRead fresh 20 (payload 3) 20 := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := run
  obtain ⟨contents, owned, _⟩ := h.stack.storage
  have digest : Core.Output.Holds checked.mem (array + 48) fresh
      (fresh + word (Hash160.hash160 key).length) (Hash160.hash160 key) :=
    contents 2 (by simp [hashItems])
  have literal : Core.Output.Holds checked.mem (array + 72) (payload 3)
      (payload 3 + word hash.length) hash := contents 3 (by simp [hashItems])
  have apart := owned.2.2.2.2.2.1.apart (owned.2.2.2.2.2.2.span
    (show (payload 3, hash) ∈ [(payload 3, hash)] from .head _))
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  rw [size, show word 20 = 20 from rfl] at literal
  rw [Hash160.hash160_length, size] at apart
  exact ⟨digest, literal, apart⟩

/-- The original two unlocking pushes and locking script reach the
depth check after inserting the selected commitment for every
scratch choice at the four hash method calls. -/
theorem pushCommitment {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result =>
        ∃ checked, PushedCommitment hash signature.data key.data ptr address array fresh
          call result checked) := by
  apply (readCommitment seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h _ _ _
  rintro ⟨ready, ⟨ended, loop, hashState, entry, read⟩, slots, earlier, _, _⟩
  obtain ⟨placed, push⟩ := read.push slots earlier rfl size
  obtain ⟨checked, step⟩ := push.check read rfl size
  exact ⟨checked, slots, earlier, ended, loop, ready, placed, hashState, entry, step⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
