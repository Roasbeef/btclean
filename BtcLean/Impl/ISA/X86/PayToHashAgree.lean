import BtcLean.Impl.ISA.Spend.ScriptHashKeyCheck
import BtcLean.Impl.ISA.X86.PayToHashThrough

/-!
  # btcd agrees with the Script rule on P2SH spends on x86-64

  Checked claims:
  * On an engine for a P2SH output around `<key> OP_CHECKSIG` Execute returns nil
    exactly when `scriptCheck` accepts the spend.
  * The same holds around a key-hash script.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Script (Token scriptCheck payToPubKeyHashScript)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (KeyScript PushSequence payToScriptHashScript)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Execute

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {k : Site} {t : State}
  {v : View} {m : Memory} {d fee d' fee' shaFee checkFee askFee budget i : Nat}
  {sdata scap data cap : Word} {bytes digest inner : List UInt8} {prior : List Token}
  {redeem sig pub push : Token} {flags : Script.Flags} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}

/-- Execute returned to its caller with this verdict. -/
def Verdict (k : Site) (ok : Bool) (t : State) : Prop :=
  t.pc = k.ra ∧ t.regs 4 = k.old + 208 ∧ (t.regs 0 == 0) = ok

/-- A nil error is a zero word. -/
theorem Final.verdict {bit : Bool} (h : Final k bit t) : Verdict k bit t := by
  obtain ⟨pc, top, r0⟩ := h
  refine ⟨pc, top.trans (by simp only [NewEngine.child]; bv_omega), ?_⟩
  rw [r0]
  cases bit <;> decide

/-- btcd's Execute on x86-64 agrees with the Script rule on every P2SH spend
around `<key> OP_CHECKSIG` whose unlocking script consists of nonempty data
pushes. -/
theorem agree_scriptHashKey
    (h : Opened p lib H I m k v d fee sdata scap data cap bytes digest)
    (s : Signer p lib H I m k v flags ⟨coins.map Coin.output, i, tx⟩ redeem.data sig.data d' fee'
      shaFee checkFee askFee budget)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes)
    (right : coin.output.scriptPubKey.code.val = payToScriptHashScript digest)
    (active : flags.p2sh = true)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (seq : PushSequence bytes (prior ++ [sig, redeem])) (few : prior.length ≤ 899)
    (lock : KeyScript redeem.data push)
    (heap : reached H fee (prior.length + 2) + budget + H.charge 24 + H.charge 24 ≤ H.room m)
    (entry : Called k t) (mem : t.mem = m) :
    Served p lib (Verdict k (scriptCheck flags coins i tx)) t := by
  rw [Spend.scriptCheck_scriptHashKey ordered selected spent left right active h.size seq lock
    h.short few]
  have plain : (!flags.witness || (tx.inputWitness i).isEmpty) = true := by
    rcases allowed with off | none
    · simp [off]
    · simp [none]
  rw [plain, Bool.and_true]
  exact (h.key seq (by omega) lock s heap entry mem).mono fun _ final => final.verdict

/-- The same for P2SH around a key-hash script. -/
theorem agree_scriptHashKeyHash
    (h : Opened p lib H I m k v d fee sdata scap data cap bytes digest)
    (s : Signer p lib H I m k v flags ⟨coins.map Coin.output, i, tx⟩ redeem.data sig.data d' fee'
      shaFee checkFee askFee budget)
    (helper : Linked p I m (btcdAMD64DupNBase, btcdAMD64DupN))
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes)
    (right : coin.output.scriptPubKey.code.val = payToScriptHashScript digest)
    (active : flags.p2sh = true)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (seq : PushSequence bytes (prior ++ [sig, pub, redeem])) (few : prior.length ≤ 898)
    (lock : redeem.data = payToPubKeyHashScript inner) (width : inner.length = 20)
    (heap : reached H fee (prior.length + 3) + (H.charge 20 + fee) + (H.charge 1 + errorCost H 21) +
      budget + H.charge 24 + H.charge 24 ≤ H.room m)
    (entry : Called k t) (mem : t.mem = m) :
    Served p lib (Verdict k (scriptCheck flags coins i tx)) t := by
  rw [Spend.scriptCheck_scriptHashKeyHashPrior ordered selected spent left right active h.size seq
    lock width h.short few]
  have plain : (!flags.witness || (tx.inputWitness i).isEmpty) = true := by
    rcases allowed with off | none
    · simp [off]
    · simp [none]
  rw [plain, Bool.and_true]
  exact (h.keyHash seq (by omega) lock width helper s heap entry mem).mono
    fun _ final => final.verdict

end BtcLean.Impl.ISA.X86.PayToHash
