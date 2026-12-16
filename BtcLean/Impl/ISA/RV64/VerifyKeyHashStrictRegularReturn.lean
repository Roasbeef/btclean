import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictRegular

/-!
  # Witnessing the regular RV64 verification return

  Choosing admitted responses carries the checked signing call,
  measured digest and public checker result on one path.

  Checked claims:
  * The reached caller exposes the corresponding verifier bit and status.
  * Every regular method has such a return under the measured input conditions.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Secp256k1
open Core.SecpParse (StrictFields Faithful)
open Core.Legacy (caller)
open LegacyWriter (MessagePost)
open LegacyWriter
open Short (Readback)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {coins : List Coin} {block : BtcLean.Block} {sign pub : Script.Token}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {hash left right : List UInt8} {pad skip : Nat} {ok : Bool}

/-- The returned state belongs to a single chain from the selected
hash through the measured parser, verifier and caller. -/
def RegularReturn (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (left right : List UInt8)
    (pad skip : Nat) (ok : Bool) (final : State) : Prop :=
  let _ := caller tx i coin
  ∃ ptr address array s t w entry x,
    Modes.HashCaller tx i coin hash signature key method ptr address array s t w entry ∧
    SelectedHash tx i coin hash signature method entry ∧ localTest entry = ok ∧
    MessagePost entry x
      (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32) ∧
    returnedTest x = ok ∧
    Exit encode sig hash signature key left right pad skip ptr address array t w x ok final

/-- A complete ordinary signing and verification path witnesses the
selected public return with the original caller, Boolean and status. -/
theorem PublicRegular.witness
    (h : PublicRegular encode sig tx i input coin hash sign pub method left right pad skip ok) :
    ∃ final, RegularReturn encode sig tx i coin hash sign.data pub.data method left right
      pad skip ok
      final ∧ Readback ok final := by
  let _ := caller tx i coin
  obtain ⟨seq, _, run⟩ := h
  obtain ⟨ptr, address, array, s, t, w, entry, x, history, origin, check, post, test, next⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) (run.withCaller seq)
  obtain ⟨final, exit, result⟩ := (next history).witness
  exact ⟨final, ⟨ptr, address, array, s, t, w, entry, x, history, origin, check, post, test,
    exit⟩, result⟩

/-- Given a weighted transaction, a matching parsed key and strict
DER, a regular signing method reaches the public caller with exactly
the Script verdict, even if a scalar is zero or out of range. -/
theorem existsRegular_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (pair : StrictFields sign.data.dropLast left right pad skip) :
    let ok := Script.scriptCheck .none coins i tx
    ∃ final, RegularReturn encode sig tx i coin hash sign.data pub.data method left right
      pad skip ok final ∧ Readback ok final :=
  (reachRegular_of_weight rep weight member ordered selected spent seq pk size same shape good
    last regular pair).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
