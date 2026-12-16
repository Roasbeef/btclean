import BtcLean.Impl.ISA.X86.VerifyUnlockPairReach

/-!
  # The x86-64 public return shares its ECDSA witnesses

  The selected comparison, hash calculation, five crypto replies,
  checker and both interpreter returns form one execution.

  Checked claims:
  * The universal statement has a joint witness with the original caller link.
  * Both RAX and the error word encode the independent Script verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

variable {left right : List UInt8} {k out : State} {copy : CheckerCopy}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {method : UInt8} {block : BtcLean.Block} {sign pub : Script.Token}

/-- The public return follows from one admitted sequence of all five
service replies on the selected input and its exact result byte. -/
structure SinglePairResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (left right : List UInt8) (verdict : Bool) (out : State) : Prop where
  /-- The three continuations meet at the same hash and verifier returns. -/
  path : letI := Core.Legacy.caller tx i coin
         ∃ array ptr address v u t d y k z,
           LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y ∧
           VerifiedTrace encode sig signature key left right y k z verdict ∧
           PairReturn hash signature key ptr address array v u out
             (some (ResultCopy hash signature key ptr address array method v u t z)) verdict
  /-- The public result and status belong to the original verifier caller. -/
  result : out.pc = 0x5000 ∧ out.regs 0 = answer verdict ∧
    (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2)

/-- A single sequence of legal replies reaches the public caller,
restores its registers and reports the independent verdict. -/
theorem PublicSingle.witness
    (h : PublicSingle encode sig tx i input coin hash sign pub method left right ok) :
    ∃ out, SinglePairResult encode sig tx i coin hash sign.data pub.data method left right ok out ∧
      out.pc = 0x5000 ∧ out.regs 0 = answer ok ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2) := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, y, k, route, _, _, ⟨z, trace⟩, suffix⟩ :=
    ComparedThrough.witness h
  obtain ⟨out, called⟩ := suffix z trace.result
  exact ⟨out, ⟨⟨array, ptr, address, v, u, t, d, y, k, z, route, trace, called⟩, called.result⟩,
    called.result⟩

/-- The weighted missing-output SINGLE path has an actual public
return with RAX and status agreeing with the selected Script result. -/
theorem existsPublicPair_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (pair : Pair32 sign.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    let ok := Script.scriptCheck .none coins i tx
    ∃ out, SinglePairResult encode sig tx i coin hash sign.data pub.data method left right ok out ∧
      out.pc = 0x5000 ∧ out.regs 0 = answer ok ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2) :=
  (reachPublicPair_of_weight rep weight member ordered selected spent seq pk size same shape
    good last single missing pair first second lo hi).witness

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
