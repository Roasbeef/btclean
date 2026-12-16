import BtcLean.Impl.ISA.X86.VerifyUnlockHashMove

/-!
  # The x86-64 HASH160 copy into the next stack slot

  The execution first retires the duplicated key. The caller can
  then initialize the third slot in place and reuse the same pool
  address for all 20 bytes, even when the key occupied fewer bytes.

  Checked claims:
  * Each of the four-response paths reaches the returned memmove
    with the computed digest and the third header ready to publish.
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
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

/-- Both source and destination are owned on the exact execution
path from the hash return through memmove. The array's occupied
end is not advanced until the caller publishes the filled slot. -/
def CopyPath (hash signature key : List UInt8) (ptr address array fresh : Word)
    (call result copied : State) : Prop :=
  ∃ returned request alloc stub,
    Removed hash signature key ptr address array fresh call result returned ∧
    Recycled signature key ptr address array fresh returned request alloc ∧
    AtTransfer array fresh alloc stub ∧
    Transferred signature key ptr address array fresh stub copied

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- With two nonempty unlocking pushes and the key-hash script,
each choice of method scratch reaches the actual memmove return.
Its destination contains all 20 bytes of HASH160 of the second push. -/
theorem copyResult {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result =>
        ∃ copied, CopyPath hash signature.data key.data ptr address array fresh
          call result copied) := by
  apply (afterDrop seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth _ _ _ _
  rintro ⟨returned, base⟩
  obtain ⟨request, alloc, ready⟩ := base.allocate
  obtain ⟨stub, transfer⟩ := ready.transfer base
  obtain ⟨copied, copiedAt⟩ := transfer.moveHash base ready
  exact ⟨copied, returned, request, alloc, stub, base, ready, transfer, copiedAt⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
