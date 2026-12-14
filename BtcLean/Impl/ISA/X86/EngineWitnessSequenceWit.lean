import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWitEntry

/-!
  # WITNESS and BIP16 on the two checked btcd routes

  The constructor runs against the selected input's witness length.
  A positive count fails in the constructor. A zero count leads to
  Execute, including the first-excess branch. Neither path requires
  witness contents or a runtime verdict.

  Checked claims:
  * The ordinary branch agrees with scriptCheck up to depth 1,000.
  * At depth 1,001 the actual checked rejection agrees with scriptCheck.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.SequenceWit

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan window)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count n : Nat} {bytes : List UInt8} {tokens : List Script.Token}

open BtcLean.Impl.ISA.X86.Execute

/-- With WITNESS and BIP16 set, the actual selected witness count
determines which checked return agrees with scriptCheck. -/
theorem agrees (flags : Script.Flags) {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) (fits : (tx.inputWitness i).length < 2 ^ 63) :
    let m := memory i tx.body.inputs.val.length (tx.inputWitness i).length bytes
    let verdict := Script.scriptCheck flags coins i tx
    if (tx.inputWitness i).isEmpty then
      PushSequenceRun permissions live respond m (regs i bytes) .unknown old 0 0 0 0x5000
        tokens.length verdict
    else
      UnexpectedVerdict permissions live respond m (regs i bytes) .unknown old 0 0 0
        (tx.inputWitness i).length verdict := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  let e := entry valid fit small (tx.inputWitness i).length
  have start := machine valid fit seq small (by omega) on hash (tx.inputWitness i) fits
  dsimp only
  split
  · rename_i empty
    rw [ite_eq_left empty] at start
    exact returns_pushSequenceAbsent flags ordered selected spent sig pk seq small depth nonempty
      on hash empty e start
  rename_i full
  have present : 0 < (tx.inputWitness i).length := by
    cases h : tx.inputWitness i <;> simp [h] at full ⊢
  rw [ite_eq_right full] at start
  exact returns_pushSequenceUnexpected flags ordered selected spent sig pk seq small depth nonempty
    on hash present e start

/-- The first excess push forces rejection in Execute unless the
constructor has already rejected an unexpected witness. -/
theorem agreesLimit (flags : Script.Flags) {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length = 1001)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) (fits : (tx.inputWitness i).length < 2 ^ 63) :
    let m := memory i tx.body.inputs.val.length (tx.inputWitness i).length bytes
    let verdict := Script.scriptCheck flags coins i tx
    if (tx.inputWitness i).isEmpty then
      PushOverLimitRun permissions live respond m (regs i bytes) .unknown old 0 0 0 0x5000
        bytes tokens verdict
    else
      UnexpectedVerdict permissions live respond m (regs i bytes) .unknown old 0 0 0
        (tx.inputWitness i).length verdict := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  let e := entry valid fit small (tx.inputWitness i).length
  have start := limitMachine valid fit seq small depth on hash (tx.inputWitness i) fits
  dsimp only
  split
  · rename_i empty
    rw [ite_eq_left empty] at start
    exact returns_pushLimitAbsent flags ordered selected spent sig pk seq small depth
      on hash empty e start
  rename_i full
  have present : 0 < (tx.inputWitness i).length := by
    cases h : tx.inputWitness i <;> simp [h] at full ⊢
  rw [ite_eq_right full] at start
  exact returns_pushLimitUnexpected flags ordered selected spent sig pk seq small depth
    on hash present e start

end BtcLean.Impl.ISA.X86.EngineWitness.SequenceWit
