import SailVerifyKeyHashWriterEnter

/-!
  # Admissible replies to all input writes

  Checked claims:
  * One connected path through the original hash and count
    calls reaches the paired output test with the measured input prefix.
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
open Script.Sighash (isSingle)
variable {after : Continuation}

/-- Each original response family admits a count and an ordered
effective input interval up to the output-count decision. -/
theorem Prefix.witness (run : Prefix tx i hash signature method size entry P) :
    let n := inputCount tx.body method.toUInt32
    ∃ out : State, out.pc = coreRV64SignatureHashBase + 690 ∧
      Modes.Cursor entry tx.body i n method
        (Modes.records tx.body i n method hash signature size) out ∧ P out := by
  obtain ⟨_, _, _, _, _, _, ⟨back, reply⟩, post⟩ := run
  obtain ⟨_, _, _, count⟩ := post back reply
  obtain ⟨_, _, _, _, _, _, _, _, rows⟩ := count.witness
  exact rows.witness

/-- Admissible responses from the original selected input yield a
paired signer with its actual caller, cursor and next state. -/
theorem ThroughInputs.witness
    (run : ThroughInputs tx i coin input hash token key method size verdict after) :
    let supplied := caller tx i coin
    let n := inputCount tx.body method.toUInt32
    ∃ ptr address array fresh, ∃ x out last s t w entry atOutputs : State,
      @Observed supplied input.scriptSig.code.val hash token.data key.data
        ptr address array fresh x out last ∧
      @AtHandler supplied hash token.data key.data ptr address array last s ∧
      Origin tx i coin hash token.data key.data method verdict ptr address array s t w entry ∧
      atOutputs.pc = coreRV64SignatureHashBase + 690 ∧
      Modes.Cursor entry tx.body i n method
        (Modes.records tx.body i n method hash token.data size) atOutputs ∧
      Paired entry atOutputs ∧ Loaded permissions Images atOutputs.mem ∧
      after ptr address array s t w entry atOutputs := by
  let supplied := caller tx i coin
  obtain ⟨ptr, address, array, fresh, x, out, last, s, observed, handler, t, w, entry,
    origin, rest⟩ := @ThroughHandler.witness supplied _ _ _ _ _ run
  obtain ⟨atOutputs, facts⟩ := Prefix.witness rest
  exact ⟨ptr, address, array, fresh, x, out, last, s, t, w, entry, atOutputs,
    observed, handler, origin, facts⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Prefix.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.ThroughInputs.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
