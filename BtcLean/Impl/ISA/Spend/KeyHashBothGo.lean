import BtcLean.Impl.ISA.Spend.KeyHashParseExitRV64
import BtcLean.Impl.ISA.Spend.KeyHashParseExitX86
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicRV64
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicX86
import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicRV64
import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicX86

/-!
  # The complete btcd signing choice for matching P2PKH keys

  The two btcd calls parse before signing. The last byte of
  the signature selects the signing method if both parsers
  succeed. No scalar width or signing mode is fixed.

  Checked claims:
  * Parser rejection, missing-output SINGLE and every regular method are covered.
  * The two public calls compute the same input verdict with flags clear.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open RV64.EngineWitness (old live window)

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}

set_option maxRecDepth 65536

/-- Both btcd machines take the parser exit, the missing-output
SINGLE branch or the ordinary signing path on the same input.
The two actual parser results and output count determine the route. -/
def BothGo (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  if keyParses key.data = true ∧ signatureParses signature.data.dropLast = true then
    if Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
      RVLegacyExecute tx i input hash signature key method verdict ∧
      XLegacyExecute tx i input hash signature key method verdict
    else
      RVOrdinaryExecute tx i input hash signature key method verdict ∧
      XOrdinaryExecute tx i input hash signature key method verdict
  else
    verdict = false ∧ RVParseRejects tx i input hash signature key verdict ∧
      XParseRejects tx i input hash signature key verdict

/-- Any final method byte and any two matching unlocking pushes
suffice for the two btcd public calls to give the independent
clear-flags result. The key and signature can both fail to parse. -/
theorem bothGo_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (last : signature.data.getLast? = some method) :
    BothGo tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold BothGo
  split
  · rename_i passed
    split
    · rename_i special
      exact ⟨rvLegacyExecute_of_weight weight member ordered selected spent seq pk size same
          passed last special.1 special.2,
        xLegacyExecute_of_weight weight member ordered selected spent seq pk size same
          passed last special.1 special.2⟩
    rename_i regular
    exact ⟨rvOrdinaryExecute_of_weight weight member ordered selected spent seq pk size same
        passed last regular,
      xOrdinaryExecute_of_weight weight member ordered selected spent seq pk size same
        passed last regular⟩
  rename_i bad
  have failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false := by
    cases hk : keyParses key.data
    · exact Or.inl rfl
    exact Or.inr (Bool.eq_false_iff.mpr (fun hs => bad ⟨hk, hs⟩))
  obtain ⟨answer, rv⟩ := rvParseReject_of_weight weight member ordered selected spent seq pk
    size same failed
  exact ⟨answer, rv, (xParseReject_of_weight weight member ordered selected spent seq pk size
    same failed).2⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
