import BtcLean.Impl.ISA.RV64.EnginePushRejected
import BtcLean.Impl.ISA.RV64.EngineReturns

/-!
  # btcd and the Script rule refuse a P2SH input that is not push-only on RV64

  Checked claims: for a P2SH output NewEngine refuses every input script that is not
  push-only, and so does the Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i : Nat} {m : Memory} {r : Nat → Word} {old : Word} {sig pk : List UInt8}
  {flags : Script.Flags} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- For a P2SH output, NewEngine refuses every input script that is not push-only,
and so does the Script rule. -/
theorem EngineCaller.refuses
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (err : PushErrorImage p live protect m old at_.script sig.length)
    (responses : PushResponses p live protect respond old m r at_.script at_.cap sig)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (bad : isPushOnly sig = false) (lock : isPayToScriptHash pk = true)
    (active : flags.p2sh = true) :
    RejectedPush p live respond old m r at_.script at_.cap sig (scriptCheck flags coins i tx) := by
  subst left right
  obtain ⟨clean, push, -, -, p2sh⟩ := h.bits
  have set : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ (0 : Word) := fun none =>
    absurd ((p2sh.mp none).symm.trans active) (by decide)
  have first := h.unlocking
  exact returns_notPushOnly ordered selected spent active h.setup at_ clean push set h.top h.link
    h.objects.1 h.free h.parser h.scanner
    ⟨first.pushAccess h.parser h.scanner h.free, first.outside, first.backing, first.contents,
      h.short.1.trans_lt (by decide), first.fits, first.limit⟩
    h.locking h.size lock bad err responses

end BtcLean.Impl.ISA.RV64.NewEngine
