import RattleSuffixSelected
import BtcLean.Impl.ISA.Spend.FullSuffixFour

/-!
  # The measured x86-64 return in the four-way suffix rejection

  Project the Core caller directly from the common observation. This
  fixes the state used for the processor runs, including its memory
  and flags, without an additional choice of interpreter execution.

  Checked claims:
  * All four public decisions agree with scriptCheck.
  * The Core x86-64 decision is the observed processor return on the
    common input after the last allocated array has been released.
-/

namespace BtcLean.Impl.ISA.X86.Rattle.FullSuffix

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Verify.SequencePool.KeyHash (flagRegisters)
open Script (Token)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
  {block : BtcLean.Block} {coins : List Coin}

/-- The same four checked returns reject the selected input, and the
Core x86-64 path includes the seven-cycle failure branch, eleven
cycles to the final delete and twelve cycles from its reply to RET. -/
theorem agree_suffix_four_of_weight (mr mx : Memory) (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (pos : 1 ≤ (Token.readAll input.scriptSig.code.val).length)
    (limit : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬Spend.Parses input.scriptSig.code.val)
    (plain : coin.output.scriptPubKey.code.val.length ≠ 23) :
    let ok := Script.scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      Spend.Malformed.SuffixObserved mr mx flags tx i input coin rv x rc xc ∧
      Paired flags tx i input coin xc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  obtain ⟨no, rv, x, rc, xc, run, bits⟩ :=
    Spend.Malformed.agree_suffix_four_of_weight mr mx flags weight member order selected spent
      short small pos limit bounds bad plain
  exact ⟨no, rv, x, rc, xc, run, liftRun short small run.2.2, bits⟩

#assert_axioms agree_suffix_four_of_weight

end BtcLean.Impl.ISA.X86.Rattle.FullSuffix
