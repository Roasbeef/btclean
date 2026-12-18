import SailVerifyKeyHashWriterStart

/-!
  # Pairing the signer at its original caller

  Checked claims:
  * The transaction and terminal method byte belong to the same
    linked signing call and the original verifier invocation.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (inputCount caller)
open BtcLean.Serialize


variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}
variable {coins : List Coin} {b : BtcLean.Block}

/-- The entering states supply the actual caller, allocation,
operand copies and measured local test for this transaction. -/
def Origin (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (verdict : Bool) (ptr address array : Word) (s t w entry : State) : Prop :=
  let supplied := caller tx i coin
  signature.getLast? = some method ∧
    Modes.HashCaller tx i coin hash signature key method ptr address array s t w entry ∧
    SelectedHash tx i coin hash signature method entry ∧ localTest entry = verdict ∧
    ∃ a b, @HashSite supplied hash signature key method ptr address array s t w a b entry

/-- Complete caller history leaves all images installed at the hash entry. -/
theorem Origin.images
    (history : Origin tx i coin hash signature bytes method verdict ptr address array
      s t w entry) :
    Loaded permissions Images entry.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, loaded⟩ := history
  exact loaded

/-- A continuation can refer to the three original allocations, handler,
helper, checker, signing entry and current state. -/
abbrev Continuation := Word → Word → Word → State → State → State → State → State → Prop

/-- The reached signing entry is shared by all responses through
the output test. The current writer states have paired paths. -/
def ThroughInputs (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (size : hash.length = 20)
    (verdict : Bool) (after : Continuation) : Prop :=
  @ThroughHandler (caller tx i coin) input.scriptSig.code.val hash token.data key.data
    fun ptr address array s => ∃ t w entry,
      Origin tx i coin hash token.data key.data method verdict ptr address array s t w entry ∧
      Prefix tx i hash token.data method size entry fun out =>
        Paired entry out ∧ Loaded permissions Images out.mem ∧
        after ptr address array s t w entry out

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Origin.images

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
