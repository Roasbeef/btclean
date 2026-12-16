import BtcLean.Impl.ISA.X86.VerifyUnlockAllRejected

/-!
  # A concrete ordinary rejection at the original caller

  The key parser can return directly or go through the empty DER
  path. Both return zero in the whole verifier result register. The
  checker consumes its low byte and then releases the same copy.

  Checked claims:
  * A failed verifier return supplies the original false result continuation.
  * Every scratch family has a witness with restored registers, RAX zero and status two.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool}

/-- A verifier failure gives the exact false byte on the same
checker frame and return link. -/
theorem VerifyFailed.falseResult {z : State} (h : VerifyFailed y z) :
    VerifierResult y z false :=
  ⟨by rw [h.result]; rfl, h.site, h.kept, h.thread, h.frame⟩

/-- The selected spend reaches the public return through an admitted
parser failure on the actual hash result and signature copy. -/
structure AllRejection (encode : Point → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash signature key : List UInt8)
    (choices : LegacyScratch) (out : State) : Prop where
  /-- Each reached return state is the input of the following continuation. -/
  path : let _ := Core.Legacy.caller tx i coin
         ∃ size array ptr address v u t d ctor back call s r y k b z,
           LegacyAllReturn tx i input coin hash signature key size ptr address array choices
             v u t d ctor back call s r y ∧
           returnedTest y = false ∧ EmptyReturn encode signature key y k b z ∧
           PairReturn hash signature key ptr address array v u out
             (some (ResultCopy hash signature key ptr address array 1 v u t z)) false true
  /-- The original caller sees the failure and the matching status. -/
  result : out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2

/-- The public rejection restores the thread pointer and the original
caller registers required by the calling convention. -/
theorem AllRejection.restored {out : State}
    (h : AllRejection encode tx i input coin hash signature key choices out) :
    out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, returned⟩ := h.path
  obtain ⟨_, _, _, _, _, _, _, _, decided⟩ := returned
  exact ⟨decided.2.1, decided.2.2.1⟩

/-- Every scratch family admits a sequence of replies ending at
a checked false return to the original caller. -/
theorem RejectsAll.witness
    (h : RejectsAll encode tx i input coin hash sign pub false) (choices : LegacyScratch) :
    ∃ out, AllRejection encode tx i input coin hash sign.data pub.data choices out := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, size, reached⟩ := h
  obtain ⟨array, ptr, address, _, v, u, t, d, ctor, back, call, _, _, run⟩ :=
    ComparedThrough.witness reached
  obtain ⟨⟨s, reply⟩, all⟩ := run choices
  obtain ⟨r, y, k, route, agree, parsed, suffix⟩ := all s reply
  obtain ⟨b, z, failed⟩ := parsed.witness
  obtain ⟨out, returned⟩ := suffix z failed.2.2.1.falseResult
  exact ⟨out, ⟨size, array, ptr, address, v, u, t, d, ctor, back, call, s, r, y, k, b, z,
    route, agree, failed, returned⟩, returned.result⟩

/-- For any scratch family the public result and error code agree
with rejection by the independent Script rule. -/
theorem existsAllRejection_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data)
    (last : sign.data.getLast? = some 1)
    (rejected : Spend.keyParses pub.data = false ∨ sign.data.dropLast = [])
    (choices : LegacyScratch) :
    ∃ out, AllRejection encode tx i input coin hash sign.data pub.data choices out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 ∧
      Script.scriptCheck .none coins i tx = false := by
  obtain ⟨failed, path⟩ := rejectAll_of_weight encode weight member ordered selected spent
    seq pk size same shape last rejected
  rw [failed] at path
  obtain ⟨out, answered⟩ := path.witness choices
  exact ⟨out, answered, answered.result.1, answered.result.2.1, answered.result.2.2, failed⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
