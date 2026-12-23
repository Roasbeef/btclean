import SailVerifySuffix
import BtcLean.Impl.ISA.Spend.FullSuffixFour

/-!
  # Four-way rejection and the paired RV64 Core return

  Checked claims:
  * After a complete bounded push prefix and a malformed suffix,
    the paired Sail return uses exactly the same final state as
    the selected four-binary comparison with scriptCheck.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.FullSuffix

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Script (Flags Token)
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {block : BtcLean.Block}

/-- The paired RV64 return and all four checked verdicts refer to
the same selected input and the same returned states. -/
theorem agree_four_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (pos : 1 ≤ (Token.readAll input.scriptSig.code.val).length)
    (limit : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬ Spend.Parses input.scriptSig.code.val)
    (plain : coin.output.scriptPubKey.code.val.length ≠ 23) :
    let ok := Script.scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      Spend.Malformed.SuffixObserved mr mx flags tx i input coin rv x rc xc ∧
      Paired flags tx i input coin rc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  obtain ⟨no, rv, x, rc, xc, run, bits⟩ := Spend.Malformed.agree_suffix_four_of_weight mr mx
    flags weight member order selected spent short small pos limit bounds bad plain
  exact ⟨no, rv, x, rc, xc, run, liftRun short small run.2.1, bits⟩

set_option linter.hashCommand false in
#assert_axioms agree_four_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.FullSuffix
