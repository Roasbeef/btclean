import BtcLean.Impl.ISA.Spend.KeyHashStacks
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCompared
import BtcLean.Impl.ISA.X86.VerifyUnlockCompared

/-!
  # The four P2PKH comparison results for a selected input

  Both btcd handlers publish Script bytes. Core tests the result
  of a call on two loaded byte ranges. The RV64 bit lives in s0
  and the x86-64 bit in R13B. The same Boolean controls all four
  observations before the signature operation.

  Checked claims:
  * Every reached library call admits a response. All responses
    produce the same bit for the same key and locking script.
  * One input and ordered coin list determine the four results.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin}

open RV64.VerifySplitFixture.KeyHash in
/-- Every resolved RV64 comparison returns to the instruction
that sets the selected bit in s0. -/
def CoreRV64Bit (sig hash : List UInt8) (signature key : Token) (bit : Bool) : Prop :=
  HashThrough sig hash signature.data key.data fun ptr address array fresh _ out =>
    ∃ z call, PushedCommitment hash signature.data key.data ptr address array fresh out z ∧
      RV64.CheckedTrace RV64.VerifySequencePool.permissions z call ∧
      AtCompare hash signature.data key.data ptr address array call ∧
      (∃ t, RV64.Memcmp.Reply 20 call t) ∧
      ∀ t, RV64.Memcmp.Reply 20 call t →
        RV64.CheckedArrives RV64.VerifySequencePool.permissions t fun u =>
          Compared hash signature.data key.data ptr address array u ∧
          u.regs 8 = if bit then 1 else 0

open X86.Verify.SequencePool.KeyHash in
/-- Every resolved x86-64 comparison returns to the instruction
that sets the selected bit in R13B. -/
def CoreX86Bit (sig hash : List UInt8) (signature key : Token) (bit : Bool) : Prop :=
  HashThrough sig hash signature.data key.data fun array ptr address fresh call result =>
    ∃ target invoked, AtCompare hash signature.data key.data ptr address array fresh
        call result target invoked ∧ LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      (∃ ret, CompareReply invoked ret) ∧
      ∀ ret, CompareReply invoked ret → ∀ scratch volatile,
        let back := compareReturn invoked ret scratch volatile
        CompareBack array ret target back ∧ ∃ out,
          Compared hash signature.data key.data ptr address array fresh target back out ∧
          (out.regs 13).truncate 8 = if bit then 1 else 0

/-- The four linked comparisons agree when both btcd slices
encode the bit observed in both Core result registers. -/
def Comparisons (i count : Nat) (sig hash : List UInt8) (signature key : Token)
    (bit : Bool) : Prop :=
  RV64Result i count sig hash signature key (Interpreter.encodeBool bit) ∧
  X86Result i count sig hash signature key (Interpreter.encodeBool bit) ∧
  CoreRV64Bit sig hash signature key bit ∧ CoreX86Bit sig hash signature key bit

/-- The two reached btcd comparison slices and the two Core
registers encode equality between the selected locking commitment
and the computed key digest for every permitted library reply. -/
theorem comparisons_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Comparisons i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
      (decide (Hash160.hash160 key.data = hash)) := by
  obtain ⟨rv, x, _⟩ := hashStacks_four fit ordered selected spent seq pk size
  refine ⟨rv, x, ?_, ?_⟩
  · apply (RV64.VerifySplitFixture.KeyHash.compareCommitment seq pk size).continueWith
    rintro _ _ _ _ _ _ _ _ ⟨z, call, push, path, entry, existsReply, next⟩
    refine ⟨z, call, push, path, entry, existsReply, fun t reply => ?_⟩
    obtain ⟨u, steps, result⟩ := next t reply
    exact ⟨u, steps, result, by simpa only [decide_eq_true_eq] using result.2.1⟩
  apply (X86.Verify.SequencePool.KeyHash.compareCommitment seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth _ _ _ _
  rintro ⟨target, invoked, cmp, entry, next⟩
  refine ⟨target, invoked, cmp, entry, Core.Memcmp.Response.possible _ _ _ _,
    fun ret reply scratch volatile => ?_⟩
  obtain ⟨returned, out, compared⟩ := next ret reply scratch volatile
  exact ⟨returned, out, compared, by simpa only [decide_eq_true_eq] using compared.equal⟩

/-- A block within the weight limit supplies the input bound
for the four comparison results on the same selected spend. -/
theorem comparisons_four_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Comparisons i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
      (decide (Hash160.hash160 key.data = hash)) :=
  comparisons_four (SequenceFixture.count_of_weight weight member) ordered
    selected spent seq pk size

end BtcLean.Impl.ISA.Spend.KeyHashFixture
