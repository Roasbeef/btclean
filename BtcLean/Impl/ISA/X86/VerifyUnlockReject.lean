import BtcLean.Impl.ISA.X86.VerifyUnlockFailureReturn
import BtcLean.Impl.ISA.Spend.KeyHashReject

/-!
  # A mismatching P2PKH commitment rejects at the public x86-64 return

  Every permitted method scratch, comparison reply and volatile register
  choice leads to the same EQUALVERIFY error and the caller's return address.
  The selected coin supplies the commitment and the input supplies both pushes.

  Checked claims:
  * `reject` pairs scriptCheck with the linked return under zero flags.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Script (scriptCheck)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Script (scriptCheck)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every admitted service execution returns the specified Boolean and
status 11 after both interpreter calls and destruction of the main stack. -/
def Rejects (sig hash signature key : List UInt8) (verdict : Bool) : Prop :=
  ComparedThrough sig hash signature key fun array ptr address _ target u =>
    ∃ t endAt, BooleanResult hash signature key array ptr address target u t ∧
      EqualFailure array ptr address signature key t endAt ∧
      ThroughStack permissions live respond coreAMD64VerifyScriptBase sp array 4
        [(ptr, signature), (address, key)] endAt
        (Decided registers live endAt.mem sp 0x6000 0x5000 11 verdict)

/-- For two nonempty data pushes and a mismatching key hash, scriptCheck and
the pinned x86-64 Core verifier both reject the selected spend. -/
theorem reject {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {signature key : Script.Token} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    scriptCheck .none coins i tx = false ∧
      Rejects input.scriptSig.code.val hash signature.data key.data
        (scriptCheck .none coins i tx) := by
  have check := Spend.scriptCheck_keyHashReject ordered selected spent rfl pk seq size different
  refine ⟨check, ?_⟩
  rw [check]
  apply (failComparison seq pk size different).extend
  intro array ptr address fresh call result target invoked out u site _
  rintro ⟨t, endAt, test, failure⟩
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  exact ⟨t, endAt, test, failure, failure.finish test handler size different⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
