import BtcLean.Impl.ISA.Spend.KeyHashTwoPushPaths
import BtcLean.Impl.ISA.Spend.KeyHashFailedAll
import BtcLean.Impl.ISA.Spend.KeyHashEncodedAllAgreement

/-!
  # SIGHASH_ALL across every key and commitment

  The public paths share the selected transaction and spent output.
  The parser, signing and comparison paths supply their own reached
  states. The independent verdict uses clear flags.

  Checked claims:
  * The four callers agree for two nonempty pushes, including both early and late failures.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (StrictFields Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- After the key size check, both parser failures and the full
strict DER path retain the measured calls and their four returns. -/
def AllKeyPaths (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (choices : LegacyScratch) (verdict : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  if keyParses key.data = false ∨ signature.data.dropLast = [] then
    verdict = false ∧
      AllFailedPaths encode tx i input coin hash signature key choices rv x rc xc
  else
    keyParses key.data = true ∧ Der.isStrict signature.data.dropLast = true ∧
    ∃ a b p q, StrictFields signature.data.dropLast a b p q ∧
      AllEncodedRuns encode sig tx i input coin hash signature key a b p q verdict ∧
      GoResult tx i input hash signature key 1 verdict rv x ∧
      RV64.VerifySplitFixture.KeyHash.Strict.AllReturn encode sig tx i coin hash
        signature.data key.data a b p q verdict rc ∧
      X86.Verify.SequencePool.KeyHash.AllFieldsResult encode sig tx i input coin hash
        signature.data key.data a b choices verdict xc

/-- With SIGHASH_ALL and two nonempty pushes, the four
public results give the selected Script verdict for every key and
commitment. Only a matching parsed key with a nonempty signature
body requires strict DER. -/
theorem agree_all_two_push_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (last : signature.data.getLast? = some 1)
    (body : Hash160.hash160 key.data = hash → keyParses key.data = true →
      signature.data.dropLast ≠ [] → Der.isStrict signature.data.dropLast = true)
    (choices : LegacyScratch) :
    let ok := scriptCheck .none coins i tx
    ∃ rv x rc xc, TwoPushPaths tx i input hash signature key
        (AllKeyPaths encode sig tx i input coin hash signature key choices)
        ok rv x rc xc ∧ FourObserved hash key ok rv x rc xc := by
  apply twoPushPaths_of_weight _ weight member ordered selected spent seq pk size
  intro same shape
  by_cases failed : keyParses key.data = false ∨ signature.data.dropLast = []
  · obtain ⟨reject, runs⟩ := reject_all_four_of_weight encode weight member ordered selected
      spent seq pk size same shape last failed
    rw [reject] at runs
    obtain ⟨rv, x, rc, xc, path, ret⟩ := runs.returned shape choices
    rw [reject]
    refine ⟨rv, x, rc, xc, ?_, ret⟩
    rw [AllKeyPaths, ite_eq_left failed]
    exact ⟨rfl, path⟩
  · have good : keyParses key.data = true := Bool.eq_true_of_not_eq_false
      (fun bad => failed (.inl bad))
    have strict := body same good (fun empty => failed (.inr empty))
    obtain ⟨a, b, p, q, fields, runs, rv, x, rc, go, coreR, more⟩ :=
      agree_all_encoded_four_of_weight rep weight member ordered selected spent seq pk size
        same good last strict
    obtain ⟨xc, coreX, ret⟩ := more choices
    refine ⟨rv, x, rc, xc, ?_, ret⟩
    rw [AllKeyPaths, ite_eq_right failed]
    exact ⟨good, strict, a, b, p, q, fields, runs, go, coreR, coreX⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
