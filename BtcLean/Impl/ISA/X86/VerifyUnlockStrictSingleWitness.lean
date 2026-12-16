import BtcLean.Impl.ISA.X86.VerifyUnlockStrictSingle

/-!
  # Actual x86-64 returns for strict DER on missing-output SINGLE

  A single choice of service replies connects the original caller,
  hash result, signature verifier and final checker cleanup. The
  resulting trace retains the actual compact branch and final status.

  Checked claims:
  * The measured return restores caller state and reports the
    Script verdict for the missing output.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool} {method : UInt8}

open Eval.LegacyHash

/-- The public return follows from one admitted sequence of
service replies on the selected input and its exact result byte. -/
structure SingleFieldsResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (left right : List UInt8) (verdict : Bool) (out : State) : Prop where
  /-- The three continuations meet at the same hash and verifier returns. -/
  path : letI := Core.Legacy.caller tx i coin
         ∃ array ptr address v u t d y k z,
           LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y ∧
           StrictTrace encode sig signature key left right y k z verdict ∧
           PairReturn hash signature key ptr address array v u out
             (some (ResultCopy hash signature key ptr address array method v u t z)) verdict
  /-- The public result and status belong to the original verifier caller. -/
  result : out.pc = 0x5000 ∧ out.regs 0 = answer verdict ∧
    (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2)

/-- The original thread base and all caller registers covered by
the calling convention survive the same measured return. -/
theorem SingleFieldsResult.restored {out : State}
    (h : SingleFieldsResult encode sig tx i coin hash signature key method left right ok out) :
    out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, returned⟩ := h.path
  obtain ⟨_, _, _, _, _, _, _, _, decided⟩ := returned
  exact ⟨decided.2.1, decided.2.2.1⟩

/-- A single sequence of legal replies reaches the public caller,
restores its registers and reports the independent verdict. -/
theorem PublicFieldsSingle.witness
    (h : PublicFieldsSingle encode sig tx i input coin hash sign pub method left right ok) :
    ∃ out, SingleFieldsResult encode sig tx i coin hash sign.data pub.data method
      left right ok out ∧
      out.pc = 0x5000 ∧ out.regs 0 = answer ok ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2) := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, y, k, route, _, _, ⟨z, trace⟩, suffix⟩ :=
    ComparedThrough.witness h
  obtain ⟨out, called⟩ := suffix z trace.result
  exact ⟨out, ⟨⟨array, ptr, address, v, u, t, d, y, k, z, route, trace, called⟩, called.result⟩,
    called.result⟩
/-- Every matching strictly encoded missing-output SINGLE spend
with a parsed key has a checked return with the Script result. -/
theorem existsEncodedSingle_of_weight (rep : Faithful encode sig)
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
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true) :
    ∃ left right x z, StrictFields sign.data.dropLast left right x z ∧
      let verdict := Script.scriptCheck .none coins i tx
      ∃ out,
        SingleFieldsResult encode sig tx i coin hash sign.data pub.data method
          left right verdict out ∧
        out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
        out.regs 0 = answer verdict ∧
        (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2) := by
  obtain ⟨a, b, x, z, pair, run⟩ :=
    reachEncodedSingle_of_weight rep weight member
      ordered selected spent seq pk size same shape good last single missing strict
  refine ⟨a, b, x, z, pair, ?_⟩
  obtain ⟨out, checked, pc, value, status⟩ := run.witness
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
