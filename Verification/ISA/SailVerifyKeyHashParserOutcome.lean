import SailVerifyKeyHashParserRejectWitness

/-!
  # Paired public verification under clear flags

  Checked claims:
  * Every recognized matching input with a method byte
    uses one of the two signing paths and an actual verifier
    return. All admitted responses return the independent
    Boolean, including failed key and DER parses.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SequencePool (headers payload)
open BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open VerifySplitFixture.KeyHash.LegacyWriter
open Script.Sighash (isSingle)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8} {token key : Script.Token}
  {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {ptr address array : Word} {s t w x a v p n o z final entry : State}
  {size : hash.length = 20}

/-- The checked key and lax syntax determine whether the client
reaches verification or first returns a parser failure. Both
outcomes retain the original selected caller and signature. -/
def Outcome (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (ok : Bool) : Prop :=
  if Spend.keyParses key.data ∧ (Der.parseLax token.data.dropLast).isSome then
    Public encode sig tx i coin input hash token key method ok
  else ok = false ∧ Rejected encode tx i coin input hash token key method

/-- For a weighted transaction and two complete pushes spending a
matching P2PKH output with a key of recognized shape, all reached
responses yield the independent clear-flags result. Every method
byte and all parser outcomes are covered. -/
theorem outcome (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    : Outcome encode sig tx i coin input hash token key method
        (Script.scriptCheck .none coins i tx) := by
  unfold Outcome
  split <;> rename_i branch
  · obtain ⟨⟨r, value⟩, parsed⟩ := Option.isSome_iff_exists.mp branch.2
    exact publicCall rep weight member ordered selected spent seq pk size same shape last
      branch.1 parsed
  apply rejectCall encode weight member ordered selected spent seq pk size same shape last
  cases good : Spend.keyParses key.data with
  | false => exact .inl rfl
  | true =>
    right
    cases parsed : Der.parseLax token.data.dropLast with
    | none => rfl
    | some data => exact False.elim (branch ⟨good, by rw [parsed]; rfl⟩)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.outcome

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
