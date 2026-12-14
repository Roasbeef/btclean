import BtcLean.Impl.ISA.RV64.ExecutePushOverLimit
import BtcLean.Impl.ISA.X86.ExecutePushOverLimit

/-!
  # Both btcd verdicts at the first excess stack item

  Both constructors select the same input and represent its empty
  scriptSig and the spent coin's locking bytes. Their machine flags
  disable WITNESS, CLEANSTACK, SIGPUSHONLY and MINIMALDATA. Each
  runtime supplies its own constructor allocations and error copy.

  Checked claims:
  * The 1,001st nonempty data push fails the independent evaluator
    with stackSize before either a Boolean or a witness test.
  * Both linked constructors succeed and both Execute calls return
    error 16. Their verdicts agree with scriptCheck under any
    specification flags for the same selected input and spent coin.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Impl.Btcd
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)

/-- With an empty scriptSig and 1,001 nonempty data pushes in at
most 10,000 locking bytes, eval and verifyScript fail with stackSize.
Both linked btcd machines with WITNESS off return the stack-size
error and agree with scriptCheck on the selected input. -/
theorem agree_btcdPushLimit {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {bytes : List UInt8} {tokens : List Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001)
    {pr px : Permissions} {mr mx : Memory} {gr gx : Nat → Word}
    {fg : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {keepR keepX : Word → Prop}
    {runR : RiscV.State → Option RiscV.State} {runX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.Execute.PushOverLimitEntry pr keepR runR mr gr grsp grlink er bytes)
    (goX : X86.Execute.PushOverLimitEntry px keepX runX mx gx fg gxsp gxfs gxlink ex bytes) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = false ∧
      (∀ checker : SignatureChecker, eval flags .base checker 0 bytes [] = .error .stackSize) ∧
      verifyScript flags ⟨coins.map Coin.output, i, tx⟩ [] bytes (tx.inputWitness i) =
        .error (.script .stackSize) ∧
      RV64.Execute.PushOverLimitRun pr keepR runR mr gr grsp er.script er.cap grlink
        bytes tokens verdict ∧
      X86.Execute.PushOverLimitRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink
        bytes tokens verdict :=
  ⟨scriptCheck flags coins i tx, rfl,
    scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth,
    fun checker => eval_pushSequenceOverLimit flags checker seq size depth,
    verifyScript_pushSequenceOverLimit flags _ _ seq size depth,
    RV64.Execute.returns_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth
      er goR,
    X86.Execute.returns_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth
      ex goX⟩

end BtcLean.Impl.ISA.Spend
