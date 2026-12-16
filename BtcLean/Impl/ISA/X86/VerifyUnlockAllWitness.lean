import BtcLean.Impl.ISA.X86.VerifyUnlockAllPublic

/-!
  # Concrete service replies and the public return

  The parser, compact initializer, scalar parser, normalizer and
  verification call each admit a response. The final verifier state
  is also the state used by the deletion and return paths.

  Checked claims:
  * The returned verifier restores the caller registers and thread pointer.
  * Every scratch family admits a complete sequence returning the public result.
  * The weighted transaction has a public verdict and status agreeing with Script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Eval.LegacyHash

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool}

/-- One sequence through the actual ordinary digest, five admitted
replies and final return reports the given public status and Boolean. -/
structure AllPairResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash signature key left right : List UInt8)
    (choices : LegacyScratch) (verdict : Bool) (out : State) : Prop where
  /-- The signature and public key are shared by all three stages. -/
  path : letI := Core.Legacy.caller tx i coin
         ∃ size array ptr address v u t d ctor back call s r y k z,
           LegacyAllReturn tx i input coin hash signature key size ptr address array choices
             v u t d ctor back call s r y ∧
           returnedTest y = verdict ∧
           VerifiedTrace encode sig signature key left right y k z verdict ∧
           PairReturn hash signature key ptr address array v u out
             (some (ResultCopy hash signature key ptr address array 1 v u t z)) verdict true
  /-- The exact verifier result and optional status are in the reached return state. -/
  result : out.pc = 0x5000 ∧ out.regs 0 = answer verdict ∧
    (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2)

/-- The same actual public return restores the original thread
pointer and all caller registers covered by the calling convention. -/
theorem AllPairResult.restored {out : State}
    (h : AllPairResult encode sig tx i input coin hash signature key left right choices ok out) :
    out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, returned⟩ := h.path
  obtain ⟨_, _, _, _, _, _, _, _, decided⟩ := returned
  exact ⟨decided.2.1, decided.2.2.1⟩

/-- For any scratch family the admitted replies have a joint
witness ending at the original caller with the indicated result. -/
theorem PublicAll.witness
    (h : PublicAll encode sig tx i input coin hash sign pub left right ok)
    (choices : LegacyScratch) :
    ∃ out, AllPairResult encode sig tx i input coin hash sign.data pub.data left right
      choices ok out ∧ out.pc = 0x5000 ∧ out.regs 0 = answer ok ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2) := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨size, reached⟩ := h
  obtain ⟨array, ptr, address, _, v, u, t, d, ctor, back, call, _, _, run⟩ :=
    ComparedThrough.witness reached
  obtain ⟨⟨s, reply⟩, all⟩ := run choices
  obtain ⟨r, y, k, route, agree, _, _, ⟨z, trace⟩, suffix⟩ := all s reply
  obtain ⟨out, done⟩ := suffix z trace.result
  exact ⟨out, ⟨⟨size, array, ptr, address, v, u, t, d, ctor, back, call, s, r, y, k, z,
    route, agree, trace, done⟩, done.result⟩, done.result⟩

/-- A weighted transaction following the ordinary path has a concrete
return with the independent Script verdict and matching status. -/
theorem existsPublicAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (pair : Pair32 sign.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (choices : LegacyScratch) :
    let ok := Script.scriptCheck .none coins i tx
    ∃ out, AllPairResult encode sig tx i input coin hash sign.data pub.data left right
      choices ok out ∧ out.pc = 0x5000 ∧ out.regs 0 = answer ok ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2) :=
  (reachPublicAll_of_weight rep weight member ordered selected spent seq pk size same shape
    good last pair first second lo hi).witness choices

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
