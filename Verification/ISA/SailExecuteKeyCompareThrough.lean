import SailExecuteKeyCompareView

/-!
  # The equality bit on all paired service paths

  The caller's paired HASH160 and commitment steps supply the
  comparison inputs. Keep the return code and both measured byte
  views as the common starting point for either Boolean branch.

  Checked claims:
  * For every admitted response on a selected spend, the equality
    routine returns the comparison of the measured digest and script
    commitment.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierInstalled EqualCode)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin}

/-- The two earlier operands, the live static images and both
comparison endpoints remain connected through the paired pops. -/
structure EqualRecord (body : TxBody) (i : Nat) (h : List UInt8)
    (key : Script.Token) (v s t : State) : Prop where
  /-- The two original slots agree with the selected spend. -/
  source : LiteralView v body i (Hash160.hash160 key.data) h
  /-- All original handler code and data survive. -/
  code : EqualCode v.mem
  /-- The original stack guard survives. -/
  guard : readLE v.mem (0x6000 + 16) 8 = 0x7000
  /-- The comparison reaches its original caller through the paired instructions. -/
  run : MeasuredEqual h key v s t
  /-- Both measured arguments and x10 agree with their independent values. -/
  view : CompareView s t h (Hash160.hash160 key.data)

/-- Every hash response reaches a paired comparison and a
continuation on its entry, comparison call and returned state. -/
def ThroughCompare (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (next : State → State → State → Prop) : Prop :=
  ThroughLiteral tx coins i input coin h signature key fun v =>
    ∃ s t, EqualRecord tx.body i h key v s t ∧ next v s t

/-- The comparison caller receives exactly the bit for the
selected coin's commitment and the public key digest. -/
theorem compare_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ThroughCompare tx coins i input coin h signature key
      (fun _ _ t => t.regs 10 = if Hash160.hash160 key.data = h then 1 else 0) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have bounds := Spend.TxLimits.of_weight weight member
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, _⟩ := verifierInstalled valid fit unlock size input
  apply (literal_of_weight weight member selected spent unlock pk size).extend
  intro z v path slots
  obtain ⟨code, guard⟩ := path.code ok
  have loaded := compareLoaded code
  obtain ⟨_, _, _, _, _, _, _, _, _, call⟩ := path.call
  obtain ⟨u, first, left, prefixTrace⟩ := firstPop call loaded guard
  obtain ⟨out, second, right, before⟩ := secondPop first left prefixTrace call loaded guard
  have items := call.2.2.2.2.1
  obtain ⟨s, t, run⟩ := measuredEqual second before right items loaded
  have view := run.reads items size
  exact ⟨s, t, ⟨slots, code, guard, run, view⟩, view.2.2.2.2.2.2.2.2⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.compare_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
