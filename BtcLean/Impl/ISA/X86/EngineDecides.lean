import BtcLean.Impl.ISA.X86.EnginePushRejected
import BtcLean.Impl.ISA.X86.EngineVerdict

/-!
  # The verdict of btcd on every P2SH spend on x86-64

  Checked claims: btcd refuses a P2SH input script that is not push-only already in
  NewEngine, and the Script rule refuses the spend as well. Together with the
  theorem for push-only input scripts, NewEngine and Execute agree with the Script
  rule on every P2SH spend without a witness and without a nested witness program.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra : Word}
  {i room : Nat} {sig pk : List UInt8} {flags : Script.Flags} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {lib : Library} {fee : Fees} {base F need spare c : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length
    sig.length} {sc : Word}

/-- For a P2SH output, NewEngine refuses every input script that is not push-only,
and so does the Script rule. -/
theorem EngineCaller.refuses
    (h : EngineCaller p live I respond H a room m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (err : PushErrorImage p live protect m old)
    (responses : PushResponses p live protect respond old fs m r f at_.script at_.cap sig)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (bad : isPushOnly sig = false) (lock : isPayToScriptHash pk = true)
    (active : flags.p2sh = true) :
    RejectedPush p live respond old fs m r f at_.script at_.cap sig
      (scriptCheck flags coins i tx) := by
  subst left right
  obtain ⟨clean, push, -, -, p2sh⟩ := h.bits
  have first := h.unlocking
  exact returns_notPushOnly ordered selected spent active h.setup at_ clean push (p2sh.trans active)
    h.top h.zero.1 h.zero.2 h.link.1 h.objects.1 h.free h.parser h.scanner
    ⟨first.pushAccess h.parser h.scanner h.free, first.outside, first.backing, first.contents,
      h.short.1.trans_lt (by decide), first.fits, first.limit⟩
    h.locking h.size lock bad err responses

/-- For every P2SH spend, btcd agrees with the full Script check. Under the witness
rule the witness must be empty, and the last push must not be a witness program. If
the input script is push-only, then NewEngine returns an engine, and Execute returns
the verdict. Otherwise NewEngine returns an error. -/
theorem EngineCaller.decides
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (g : Supplies p lib H a fee I m tx.body base F need)
    (grows : PayToHash.Grows p lib H fee.stack) (image : PayToHash.Image p I m)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (rich : 543 * F + H.charge 96 + 6 * H.charge 24 + c ≤ spare)
    (err : PushErrorImage p live protect m old)
    (responses : PushResponses p live protect respond old fs m r f at_.script at_.cap sig)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (lock : isPayToScriptHash pk = true) (active : flags.p2sh = true)
    (plain : flags.witness = true → tx.inputWitness i = [] ∧
      witnessProgram? (FinalData.last sig).data = none ∧ RedeemStack p live respond m r f old fs) :
    (isPushOnly sig = true ∧ ∃ vm pair main alt s, Built true p live respond old fs vm pair main alt
        r f m at_.script (word sig.length) at_.cap s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra)) ∨
    (isPushOnly sig = false ∧ RejectedPush p live respond old fs m r f at_.script at_.cap sig
      (scriptCheck flags coins i tx)) := by
  cases push : isPushOnly sig with
  | true => exact .inl ⟨rfl, h.redeems g grows image copy rich ordered selected spent left right
      push lock active plain⟩
  | false => exact .inr ⟨rfl, h.refuses err responses ordered selected spent left right push lock
      active⟩

end BtcLean.Impl.ISA.X86.NewEngine
