import BtcLean.Impl.ISA.RV64.VerifyKeyHashAdvance

/-!
  # RV64 Core reaches the commitment in the selected script

  Keep each continuation under the corresponding choice of
  cryptographic scratch memory. The stack and cursor belong
  to one execution of the actual interpreter.

  Checked claims:
  * The caller reaches the push of the selected output's commitment after two charged operations.
  * The original signature, key and new digest occupy the stack.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same four scratch areas lead from the call to HASH160
through the depth check and the next reader entry. -/
def AtCommitment (sig hash signature key : List UInt8) : Prop :=
  HashThrough sig hash signature key fun ptr address array fresh _ out =>
    ∃ t w, Stacked ptr address array fresh signature key out t ∧
      Continued ptr address array hash signature key t w

/-- For each selected P2PKH spend the real interpreter returns
to its reader at the direct push, with two charged operations
and three owned items including the digest of the key. -/
theorem reachCommitment {input : TxIn} {coin : Coin} {signature key : Script.Token}
    {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    AtCommitment input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨ptr, address, array, fresh, x, start, after⟩ := stackResult seq pk size
  refine ⟨ptr, address, array, fresh, x, start, fun first => ?_⟩
  obtain ⟨z, sha, next⟩ := after first
  refine ⟨z, sha, fun second => ?_⟩
  obtain ⟨v, w, u, ready, later⟩ := next second
  refine ⟨v, w, u, ready, fun third => ?_⟩
  obtain ⟨t, fin, last⟩ := later third
  refine ⟨t, fin, fun fourth => ?_⟩
  obtain ⟨returned, placed, stack⟩ := last fourth
  obtain ⟨w, cont⟩ := stack.advance (fin.origin fourth) returned (fin.control fourth) size
  exact ⟨returned, placed, w, stack, cont⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
