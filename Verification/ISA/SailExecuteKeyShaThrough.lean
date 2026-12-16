import SailExecuteKeyShaAt

/-!
  # A paired path from the selected spend to RIPEMD-160 Write

  The measured SHA-256 argument names the second unlocking push.
  The wrapper copies its return into a distinct slice and
  initializes the RIPEMD-160 receiver on that same path.

  Checked claims:
  * All allowed SHA-256 replies lead to the linked Write request.
  * Every scratch assignment admits a paired request and return.
  * The actual Write slice contains the SHA-256 of the measured key.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Spend (PushSequence)
open EngineWitness.KeyHash (ShaReturned shaReply)
open Tokenizer (sliceBase)
open EngineWitness.KeyHash (methodBase)

set_option maxRecDepth 65536

variable {i : Nat} {sig pk h : List UInt8} {signature key : Script.Token} {t u w : State}
  {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin} {back a : State} {scratch : Memory}

/-- The source pointer and length at SHA-256 refer to the selected
push. The reached Write call receives precisely its digest and an
initialized five-word receiver. -/
theorem WriteSelected.arguments (path : WriteSelected tx coins i input coin h signature key
    u back t w) :
    let sig := input.scriptSig.code.val
    u.pc = btcdRV64Sha256Base ∧
    u.regs 10 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    u.regs 11 = word key.data.length ∧
    (∀ j (hj : j < key.data.length), u.mem (u.regs 10 + word j) = key.data[j].toBitVec) ∧
    w.pc = btcdRV64RipemdWriteBase ∧ w.regs 1 = btcdRV64Ripemd160Base + 254 ∧
    w.regs 10 = methodBase + 64 ∧ w.regs 11 = methodBase + 236 ∧
    w.regs 12 = 32 ∧ w.regs 13 = 32 ∧
    (∀ j (hj : j < (Sha256.sha256 key.data).length),
      w.mem (w.regs 11 + word j) = (Sha256.sha256 key.data)[j].toBitVec) ∧
    ∀ j : Fin 5, readLE w.mem (w.regs 10 + word (4 * j.val)) 4 =
      (Ripemd160.initialHash[j.val]'j.isLt).toBitVec.zeroExtend 64 := by
  obtain ⟨⟨⟨_, _, step, actual, _⟩, _⟩, write, _⟩ := path
  have call := write.call
  obtain ⟨_, _, _, _, _, _, _, _, bytes⟩ := actual
  exact ⟨step.call.pc, step.call.ptr, step.call.len, bytes,
    call.pc, call.link, call.ctx, call.src, call.size.1, call.size.2, call.digest, call.words⟩

/-- One reached SHA-256 request admits every assignment of private
scratch. Every allowed response continues to a paired Write request. -/
def WriteThrough (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (u : State) : Prop :=
  ShaSelected tx coins i input coin h signature key u ∧
  (∀ heap, ∃ back, shaReply heap u = some back ∧ ShaReturned u back) ∧
  ∀ back, ShaReturned u back →
    ∃ t w, WriteSelected tx coins i input coin h signature key u back t w

/-- The arbitrary scratch assignment selects a concrete response
and a paired continuation from the same reached SHA-256 state. -/
theorem WriteThrough.witness (run : WriteThrough tx coins i input coin h signature key u)
    (heap : Memory) :
    ∃ back t w, shaReply heap u = some back ∧
      WriteSelected tx coins i input coin h signature key u back t w := by
  obtain ⟨back, yes, answer⟩ := run.2.1 heap
  obtain ⟨t, w, path⟩ := run.2.2 back answer
  exact ⟨back, t, w, yes, path⟩

/-- The weight-bounded selected input reaches the paired Write
request for every allowed SHA-256 response on its second push. -/
theorem write_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ∃ u, WriteThrough tx coins i input coin h signature key u := by
  obtain ⟨u, run⟩ := sha_of_weight weight member selected spent unlock pk size
  refine ⟨u, run, run.serve, ?_⟩
  intro back answer
  obtain ⟨t, reached⟩ := run.respond (Spend.TxLimits.of_weight weight member) unlock size answer
  exact ⟨t, reached.write⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.WriteSelected.arguments
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.WriteThrough.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.write_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
