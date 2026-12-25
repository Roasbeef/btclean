import BtcLean.Impl.ISA.RV64.ScriptHashAgree
import BtcLean.Impl.ISA.RV64.ScriptHashKeyHashExecute

/-!
  # P2SH around P2PKH in btcd on RV64

  Checked claims:
  * Execute answers as the Script rule for every P2SH input whose redeem script
    is a key-hash script, whose unlocking script has nonempty data pushes and
    whose witness rule is off or has nothing to do.
  * The same holds from the entry of NewEngine to the return of Execute.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {I : Word → Prop}
  {m : Memory} {old g vm pair main ra sdata scap data cap txs : Word}
  {unlocking digest inner : List UInt8} {prior : List Script.Token}
  {sig key redeem : Script.Token} {flags : Script.Flags} {t : State}
  {depth e k fee e' fee' budget i count : Nat} {coins : List Coin} {tx : Tx} {input : TxIn}
  {coin : Coin} {live : Word → Prop} {respond : State → Option State} {r : Nat → Word}

/-- Execute agrees with the Script rule. -/
theorem agree_executeKeyHash (services : Services p lib H S V E e fee e' fee' k)
    (concats : Concats p lib H)
    (h : Opened p H I S V E m old g vm pair main sdata scap data cap txs depth e e' k unlocking
      digest flags ⟨coins.map Coin.output, i, tx⟩)
    (verify : VerifyCode p I m) (dup : Linked p I m (btcdRV64DupNBase, btcdRV64DupN))
    (deep : 344 + k ≤ depth)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = unlocking)
    (right : coin.output.scriptPubKey.code.val = Spend.payToScriptHashScript digest)
    (active : flags.p2sh = true)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (seq : Spend.PushSequence unlocking (prior ++ [sig, key, redeem])) (few : prior.length ≤ 898)
    (lock : redeem.data = Script.payToPubKeyHashScript inner) (width : inner.length = 20)
    (even : ra &&& ~~~1 = ra)
    (cost : ∀ arr data cap heap slices, Spend.TxRead.body heap (vm + 8) = tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices i) redeem.data sig.data heap + H.charge 1 ≤ budget)
    (room : redeemCost H (prior.length + 3) fee + keyHashCost H fee budget ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧
      (u.regs 10 == 0) = Script.scriptCheck flags coins i tx ∧ ∀ x, I x → u.mem x = m x) t := by
  have rule := Spend.scriptCheck_scriptHashKeyHashPrior (flags := flags) ordered selected spent left
    right active h.hash seq lock width h.short few
  have rest : (!flags.witness || (tx.inputWitness i).isEmpty) = true := by
    rcases allowed with off | empty
    · simp [off]
    · simp [empty]
  rw [rest, Bool.and_true] at rule
  refine executeKeyHashRun services concats h verify dup deep seq (by omega) lock width even cost
    room pc link top thread ptr mem fun u pc sp g' answer kept => .done ⟨pc, sp, g', ?_, kept⟩
  rw [rule, Bool.eq_iff_iff, answer, Bool.and_eq_true, decide_eq_true_iff]
  refine and_congr_right fun _ => ?_
  rcases Spend.keyHashAnswer flags ⟨coins.map Coin.output, i, tx⟩ .base inner sig.data
    key.data with _ | _ | _ <;> simp [Spend.passes]

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on every
P2SH spend of a key-hash redeem script by nonempty data pushes. -/
theorem agree_scriptHashKeyHash
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count unlocking.length}
    (h : HashEntry p live I respond H S V E depth e fee e' fee' k budget m r old ra at_ digest flags
      ⟨coins.map Coin.output, i, tx⟩
      (redeemCost H (prior.length + 3) fee + keyHashCost H fee budget) sig redeem)
    (concats : Concats p (Responds respond) H) (verify : VerifyCode p I m)
    (dup : Linked p I m (btcdRV64DupNBase, btcdRV64DupN)) (deep : 344 + k ≤ depth)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = unlocking)
    (right : coin.output.scriptPubKey.code.val = Spend.payToScriptHashScript digest)
    (seq : Spend.PushSequence unlocking (prior ++ [sig, key, redeem])) (few : prior.length ≤ 898)
    (lock : redeem.data = Script.payToPubKeyHashScript inner) (width : inner.length = 20) :
    ∃ vm pair main alt s, ReturnedHash p live respond old vm pair main alt r m at_.script
        (word unlocking.length) at_.cap s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  have some_ : 0 < unlocking.length := by
    refine List.length_pos_iff.mpr fun nil => ?_
    exact absurd (seq.nil_iff.mp nil) (by simp)
  obtain ⟨vm, pair, main, alt, s, ret, opened, ⟨sp, g, ptr⟩, room, cost⟩ := h.start some_ rfl
    (List.getElem?_eq_some_iff.mp selected).1 seq.dataPushes.pushOnly
  have wide : ∀ x, I x → I x ∨ Inner pair 48 x := fun _ => .inl
  have frame := h.frame ret
  exact ⟨vm, pair, main, alt, s, ret, (agree_executeKeyHash (t := invoke s ra) h.services concats
    opened (verify.after frame wide) ⟨dup.1, dup.2.1.mono wide, dup.now frame⟩ deep ordered selected
    spent left right h.rules.1 (.inl h.rules.2) seq few lock width h.even.2 cost room rfl rfl sp g
    ptr rfl).bind fun t done => .done ⟨done.1, done.2.1, done.2.2.2.1⟩⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
