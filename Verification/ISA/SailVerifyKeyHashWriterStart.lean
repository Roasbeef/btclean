import SailVerifyKeyHashWriterPrefix

/-!
  # The actual checker that initiated regular signing

  Checked claims:
  * Each measured transaction and its response family retain the
    original helper, allocation history and selected hash entry.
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
open LegacyWriter.Modes (Cursor records HashCaller InputsThrough HashThrough)

variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}

/-- Keeping the original caller and the entire prefix response
family also preserves the space for the final Boolean. -/
theorem start
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (run : InputsThrough tx i coin input hash token key method size verdict next) :
    CheckSigThrough (supplied := caller tx i coin) input.scriptSig.code.val hash
      token.data key.data fun ptr address array s =>
        ∃ t w entry, token.data.getLast? = some method ∧
          HashCaller tx i coin hash token.data key.data method ptr address array s t w entry ∧
          SelectedHash tx i coin hash token.data method entry ∧ localTest entry = verdict ∧
          Prefix tx i hash token.data method size entry (next entry) := by
  let supplied := caller tx i coin
  have sa := (seq.bounds token (by simp)).2
  have kb := (seq.bounds key (by simp)).2
  dsimp only [Modes.InputsThrough, CountThrough, VersionThrough, CheckSigThrough] at run ⊢
  apply OperandsThrough.extend run
  rintro ptr address array fresh out z cmp after prior _ origin _ _ _ _ _
    ⟨d, e, s, test, pass, path, site, t, w, a, b, entry, last, checker, grant, copy, call,
      selected, expected, remaining⟩
  exact ⟨d, e, s, test, pass, path, site, t, w, entry, last,
    ⟨(origin.reuse sa kb).1, origin.booleanSpace sa kb, a, b, checker, grant, copy, call⟩,
    selected, expected, remaining⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.start

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
