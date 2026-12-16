import BtcLean.Impl.ISA.Spend.KeyHashMismatchFour
import BtcLean.Impl.ISA.Spend.KeyHashShapeFour

/-!
  # Lifting a signing proof to every pushed key

  The two early exits are independent of the signing method.
  Discharge them once for the four public entry paths, retaining
  the same final states for the selected continuation.

  Checked claims:
  * The four callers report the independent verdict, including both early failures.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

set_option maxRecDepth 65536


/-- The checked path depends on the digest comparison and the SEC1
tag and size. Only a matching key of the measured shape can reach
the method-specific continuation. -/
def TwoPushPaths (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8) (signature key : Token)
    (next : Bool → Btcd.RiscV.State → X86.State → Btcd.RiscV.State → X86.State → Prop)
    (verdict : Bool) (rv : Btcd.RiscV.State) (x : X86.State)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  if Hash160.hash160 key.data = hash then
    PublicVerdicts tx i input hash verdict rv x rc xc ∧
      ((¬ HasKeyShape key.data ∧ verdict = false ∧
          BadShapePaths tx i input hash signature key rv x rc xc) ∨
        (HasKeyShape key.data ∧ next verdict rv x rc xc))
  else
    verdict = false ∧ MismatchPaths tx i input hash signature key rv x rc xc

/-- A continuation proved for matching, correctly sized keys
extends to arbitrary pushed keys and every twenty-byte commitment.
The actual four paths and the register observations share their
final states on all three branches. -/
theorem twoPushPaths_of_weight
    (next : Bool → Btcd.RiscV.State → X86.State → Btcd.RiscV.State → X86.State → Prop)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (later : Hash160.hash160 key.data = hash → HasKeyShape key.data →
      let ok := scriptCheck .none coins i tx
      ∃ rv x rc xc, next ok rv x rc xc ∧ PublicVerdicts tx i input hash ok rv x rc xc) :
    let ok := scriptCheck .none coins i tx
    ∃ rv x rc xc, TwoPushPaths tx i input hash signature key next ok rv x rc xc ∧
      FourObserved hash key ok rv x rc xc := by
  by_cases same : Hash160.hash160 key.data = hash
  · by_cases shape : HasKeyShape key.data
    · obtain ⟨rv, x, rc, xc, run, ret⟩ := later same shape
      refine ⟨rv, x, rc, xc, ?_, ret.observed same⟩
      rw [TwoPushPaths, ite_eq_left same]
      exact ⟨ret, .inr ⟨shape, run⟩⟩
    · obtain ⟨bad, runs⟩ := reject_bad_shape_four_of_weight weight member ordered selected
        spent seq pk size same shape
      rw [bad] at runs
      obtain ⟨rv, x, rc, xc, run, ret⟩ := runs.witness
      rw [bad]
      refine ⟨rv, x, rc, xc, ?_, ret.observed same⟩
      rw [TwoPushPaths, ite_eq_left same]
      exact ⟨ret, .inl ⟨shape, rfl, run⟩⟩
  · obtain ⟨bad, runs⟩ := reject_four_of_weight weight member ordered selected spent seq pk
      size same
    rw [bad] at runs
    obtain ⟨rv, x, rc, xc, run, ret⟩ := runs.witness same
    rw [bad]
    refine ⟨rv, x, rc, xc, ?_, ret⟩
    rw [TwoPushPaths, ite_eq_right same]
    exact ⟨rfl, run⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
