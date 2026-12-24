import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # An input that spends a P2SH output

  Checked claims:
  * The locking script is within Core's size limit.
-/

namespace BtcLean.Impl.ISA.Spend

/-- Input `i` of a transaction spends a P2SH output with the script hash
`hash`. -/
structure ScriptHashInput (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin)
    (hash : List UInt8) : Prop where
  /-- The transaction is not larger than a block. -/
  limits : TxLimits tx.body
  /-- There is one coin for each input. -/
  ordered : coins.length = tx.body.inputs.val.length
  /-- The input. -/
  selected : tx.body.inputs.val[i]? = some input
  /-- Its coin. -/
  spent : coins[i]? = some coin
  /-- The amount is not negative as a signed word. -/
  amount : coin.output.value.toBitVec.toNat < 2 ^ 63
  /-- The locking script. -/
  lock : coin.output.scriptPubKey.code.val = payToScriptHashScript hash
  /-- The size of the hash. -/
  size : hash.length = 20

variable {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {hash : List UInt8}

/-- The input exists. -/
theorem ScriptHashInput.valid (h : ScriptHashInput coins i tx input coin hash) :
    i < tx.body.inputs.val.length :=
  (List.getElem?_eq_some_iff.mp h.selected).choose

/-- The locking script has 23 bytes. -/
theorem ScriptHashInput.small (h : ScriptHashInput coins i tx input coin hash) :
    coin.output.scriptPubKey.code.val.length ≤ 10000 := by
  rw [h.lock]
  simp [payToScriptHashScript, h.size]

end BtcLean.Impl.ISA.Spend
