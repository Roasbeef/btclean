import SailVerifyKeyHashWriterHash

/-!
  # An admitted paired signing return

  Checked claims:
  * The same reached writer, key and signature yield
    one explicit paired return with both the full message
    and its double hash.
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

open Core.Legacy (outputCount)
open Core.Legacy (inputCount caller)
open BtcLean.Serialize


variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}
variable {coins : List Coin} {b : BtcLean.Block}
open Script.Sighash (isSingle)
variable {after : Continuation}

/-- The original public caller has an admissible path through
the preimage and both finalizers to this actual returned state. -/
theorem ThroughHash.witness
    (run : ThroughHash tx i coin input hash token key method size verdict after) :
    let supplied := caller tx i coin
    ∃ ptr address array fresh, ∃ x out last s t w entry atHash returned : State,
      @Observed supplied input.scriptSig.code.val hash token.data key.data
        ptr address array fresh x out last ∧
      @AtHandler supplied hash token.data key.data ptr address array last s ∧
      Origin tx i coin hash token.data key.data method verdict ptr address array s t w entry ∧
      atHash.pc = coreRV64SignatureHashBase + 740 ∧
      Modes.Sending entry tx.body i method (Modes.message tx.body i hash token.data method)
        atHash ∧ Paired entry atHash ∧ Loaded permissions Images atHash.mem ∧
      MessagePost entry returned (Script.Sighash.digest (Modes.message tx.body i hash
        token.data method)) ∧
      Returned atHash returned ∧ Result tx i hash token.data method verdict entry returned ∧
      after ptr address array s t w entry returned := by
  let supplied := caller tx i coin
  obtain ⟨ptr, address, array, fresh, x, out, last, s, t, w, entry, atHash, observed, handler,
    origin, pc, preimage, paired, kept, finish⟩ := ThroughMessage.witness run
  obtain ⟨returned, facts⟩ := DigestThrough.witness finish
  exact ⟨ptr, address, array, fresh, x, out, last, s, t, w, entry, atHash, returned,
    observed, handler, origin, pc, preimage, paired, kept, facts⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.ThroughHash.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
