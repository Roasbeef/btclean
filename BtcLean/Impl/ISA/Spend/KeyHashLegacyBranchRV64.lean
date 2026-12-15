import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCut
import BtcLean.Impl.ISA.Spend.KeyHashLegacyHashRV64

/-!
  # Selecting the legacy signing path on RV64

  Checked claims:
  * The last signature byte and the transaction's output count
    select the actual instruction following the branch.
  * Each pair of independent scratch choices reaches the same mode.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- Extend the same reached signing call for each pair of earlier scratch choices. -/
theorem RVHashThrough.advance {verdict : Bool} {P Q : UInt8 → State → Prop}
    (path : RVHashThrough tx i input hash signature key verdict P)
    (more : ∀ {method j t u}, signature.data.getLast? = some method →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j t u → P method u → Q method u) :
    RVHashThrough tx i input hash signature key verdict Q := by
  apply RVLegacyThrough.advance path
  rintro _ _ _ _ _ ⟨k, l, start, ask, go⟩
  refine ⟨k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, again⟩ :=
    go scratch
  refine ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, atStart, t, result, method, a, last, call, rest⟩ :=
    again privateStack
  exact ⟨b, s, answer, run, mem, atStart, t, result, method, a, last, call, more last call rest⟩

/-- The state at either signing path retains all the linked helper images. -/
def RVLegacyBranch (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  RVHashThrough tx i input hash signature key verdict fun method u =>
    ∃ v, SigningCut u v
      (if Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then 84 else 116) ∧
      SigningImages v.mem

/-- Only SINGLE without a paired output reaches the allocation at +84.
The other modes and the in-range case reach the script processing at +116. -/
theorem rvLegacyBranch (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyBranch tx i input hash signature key (scriptCheck .none coins i tx) := by
  apply RVHashThrough.advance (rvLegacyHash bounds ordered selected spent unlock locking
    size same passed)
  intro _ _ _ _ _ entry _
  obtain ⟨v, cut⟩ := entry.branch
  exact ⟨v, cut, entry.helpers.after cut.kept⟩

/-- The block weight bound implies the layout bounds needed by
the checked mode and output count branch. -/
theorem rvLegacyBranch_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyBranch tx i input hash signature key (scriptCheck .none coins i tx) :=
  rvLegacyBranch (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
