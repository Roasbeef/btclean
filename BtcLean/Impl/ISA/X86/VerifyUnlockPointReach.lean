import BtcLean.Impl.ISA.X86.VerifyUnlockInputPoint

/-!
  # The first outpoint from the reached count return

  The checker selection makes the original vector nonempty. The
  serializer begins with record zero even when the selected script
  belongs to a later record. Every preceding service remains scoped
  to the same caller.

  Checked claims:
  * On every selected ordinary method-one P2PKH path the first two
    outpoint writes buffer the exact independent prefixes.
  * The earlier expected signature test remains the selected Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize
open Core.Legacy (inputPrefix)
variable {sig pub : Script.Token} {b : BtcLean.Block} {coins : List Coin}

/-- A nonempty input loop that executes the first outpoint from the
actual count return. The selected checker and current index remain distinct. -/
def FirstPoint (body : TxBody) (i : Nat) (coin : Coin) (hash signature : List UInt8)
    (s out : State) (first second : Memory) : Prop :=
  let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1
  let prefixBytes := inputPrefix body 1
  ∃ x arm mid, body.inputs.val[0]? = some x ∧ CheckedTrace permissions s arm ∧
    arm.pc = coreAMD64SignatureHashBase + 324 ∧ arm.mem = loopFrame s.mem hashSP i ∧
    PointWrites arm mid out 0 prefixBytes x first second ∧
    Core.Sha.Buffered mid.mem writerContext (pre.take (prefixBytes.length + 32)) ∧
    Core.Sha.Buffered out.mem writerContext (pre.take (prefixBytes.length + 36)) ∧
    InputCursor body i coin hash signature 0
      (prefixBytes ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout) out

/-- The count response supplies a nonempty vector, so both outpoint
calls execute for the first input with the actual selected caller. -/
theorem CountWritten.firstPoint
    (h : CountWritten tx i hash signature s start out first second)
    (prior : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back call
      scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (a b : Memory) :
    ∃ y, FirstPoint tx.body i coin hash signature out y a b := by
  obtain ⟨arm, path, site, heap, live⟩ := h.beginInputs prior limits selected size bound
  have valid := live.source.valid
  have firstSlot : 0 < tx.body.inputs.val.length := by omega
  obtain ⟨mid, y, point, done⟩ := live.point size site firstSlot a b
  have agree := point.preimage valid size firstSlot
  have base : inputBytes tx.body i hash signature size 0 = inputPrefix tx.body 1 :=
    (Core.Legacy.inputPrefix_eq valid _).symm
  rw [base] at point done
  dsimp only at agree
  rw [base] at agree
  exact ⟨y, tx.body.inputs.val[0], arm, mid, List.getElem?_eq_getElem firstSlot,
    path, site, heap, point, agree.1, agree.2, done⟩

/-- The actual first outpoint is buffered for every earlier service
choice on a matching method-one spend. The expected functional result
comes from the same selected input as the independent Script test. -/
theorem reachPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1) :
    CountThrough tx i input coin hash sig pub (fun d _ out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      ∀ a b, ∃ y, FirstPoint tx.body i coin hash sig.data out y a b) := by
  have limits := Spend.TxLimits.of_weight weight member
  apply reachCount limits selected seq pk size same good last
  intro ptr address array v u t d ctor back call scratch s start out first second version count
  exact ⟨version.decision.agrees weight member ordered selected spent seq pk size same good,
    count.firstPoint version limits selected size (seq.bounds sig (by simp)).2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
