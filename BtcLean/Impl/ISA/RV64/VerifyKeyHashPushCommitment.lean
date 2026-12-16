import BtcLean.Impl.ISA.RV64.VerifyKeyHashPlacedStore

/-!
  # The four RV64 Core stack items before EQUALVERIFY

  The reached allocator fixes the destination. We can now read
  both operands from the same stack without assuming equality.

  Checked claims:
  * The caller leaves two separate twenty-byte operands above the original pair.
  * The private allocator index advances from three to four.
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

/-- The actual reader return and spare insertion lead to four
owned items with the allocator positioned after the fourth one. -/
def PushedCommitment (hash signature key : List UInt8) (ptr address array fresh : Word)
    (out z : State) : Prop :=
  (∃ u, ReadCommitment hash signature key ptr address array fresh out u ∧
    Placed ptr address array (payload 3) hash signature key u z) ∧
  VerifySequencePool.index z.mem = 4 ∧
  Store permissions live z.mem (sp + 56)
    [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key), (payload 3, hash)]
    array 4 (reader 20) 20

/-- The two adjacent operands are disjoint twenty-byte sequences.
The lower one contains the key digest and the upper one contains
the commitment selected by the locking script. -/
theorem PushedCommitment.pair
    (run : PushedCommitment hash signature key ptr address array fresh out z)
    (size : hash.length = 20) :
    Core.Output.Holds z.mem (array + 48) (payload 2) (payload 2 + 20) (Hash160.hash160 key) ∧
    Core.Output.Holds z.mem (array + 72) (payload 3) (payload 3 + 20) hash ∧
    DisjointRead (payload 2) 20 (payload 3) 20 := by
  obtain ⟨contents, _, _⟩ := run.2.2.contents
  have digest : Core.Output.Holds z.mem (array + 48) (payload 2)
      (payload 2 + word (Hash160.hash160 key).length) (Hash160.hash160 key) :=
    contents 2 (by simp)
  have literal : Core.Output.Holds z.mem (array + 72) (payload 3)
      (payload 3 + word hash.length) hash := contents 3 (by simp)
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  rw [size, show word 20 = 20 from rfl] at literal
  exact ⟨digest, literal, away (by decide)⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For each choice of the four crypto scratch memories the linked
Core interpreter pushes the selected hash immediately above the
digest and passes the stack depth check. -/
theorem pushCommitment {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array fresh _ out =>
        ∃ z, PushedCommitment hash signature.data key.data ptr address array fresh out z) := by
  apply HashThrough.continueWith (readCommitment seq pk size)
  rintro ptr address array fresh _ out done origin ⟨u, reached⟩
  obtain ⟨t, w, stack, cont, supply, read⟩ := reached.1
  obtain ⟨dst, z, placed⟩ := read.place cont stack origin done supply size
  obtain ⟨_, mark, _⟩ := supply.2.2.2 _ _ read.1
  obtain ⟨y, path, tail⟩ := placed.1
  obtain ⟨rfl, next⟩ := VerifySequencePool.spare path mark (by decide)
  exact ⟨z, ⟨u, reached, placed⟩, (VerifySequencePool.unchanged tail).trans next,
    placed.store read cont stack origin supply size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
