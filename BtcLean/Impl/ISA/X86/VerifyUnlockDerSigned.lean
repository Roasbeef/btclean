import BtcLean.Impl.ISA.X86.VerifyUnlockDerTrace
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySingleReach
import BtcLean.Impl.ISA.Spend.LegacyHashSignedPair

/-!
  # The signed input reaches a successful x86-64 DER return

  This is the same third input and missing-output SINGLE digest used
  for the four legacy hash returns. The independent Script rule accepts
  the example. Linked execution here ends at the verifier's second
  parser test, before normalization and ECDSA verification.

  Checked claims:
  * Every admitted earlier response reaches the parser guarantees for
    a matching key and two unpadded in-range fields.
  * The signed example admits a complete route through all three
    service replies to the checked DER success return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out : State} {code : Nat} {output : List UInt8}

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {method : UInt8} {block : BtcLean.Block} {sigToken keyToken : Script.Token}

/-- The selected input reaches both parser objects for every admitted
reply. The expected ECDSA result at the hash return agrees with the
independent Script verdict for that same input and coin. -/
theorem reachParsedPair_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data) (parsed : Spend.keyParses keyToken.data = true)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (pair : Pair32 sigToken.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ t d y k,
        LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d y ∧
        PairChecked encode sig sigToken.data keyToken.data left right y k ∧
        returnedTest y = Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacySingle_of_weight weight member orderedCoins selected spent seq pk size
    same good last single missing).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, route, agreement⟩
  obtain ⟨k, ran⟩ := route.parsePair size (seq.bounds sigToken (by simp)).2 good
    parsed pair first second lo hi rep
  exact ⟨t, d, y, k, route, ran, agreement⟩

open Spend.LegacyHashExample (signedSingle signedCoins signedSingle_fields
  signedSingle_fields32 signedSingle_accepts)

/-- The signed SINGLE example has both real objects in a single reached
verifier state at offset 165. The independent Script rule accepts it. -/
theorem signedPair (rep : Faithful encode sig) :
    let f := signedSingle
    ∃ left right array ptr address v x t d y k b e w q s u out,
      Pair32 f.signature.data.dropLast left right ∧
      LegacyHashReturn f.tx 2 f.coin f.hash f.signature.data f.key.data
        ptr address array 0x83 v x t d y ∧
      AtPublicParser f.key.data y k ∧ PublicReply encode k b ∧
      AtDerEntry f.signature.data y b e ∧ AtCompact e w ∧ CompactReply w q ∧
      AtPair left right b e q s ∧ ShaReply.argument s.mem (s.regs 2) 64 = left ++ right ∧
      PairReply sig s u ∧ ParsedDer sig left right y b e u out ∧
      out.pc = coreAMD64PubKeyVerifyBase + 165 ∧ out.regs 0 = 1 ∧
      KeyResult encode f.key.data 1 (ShaReply.argument out.mem verifySP 64) ∧
      CompactResult sig (left ++ right) 1 (ShaReply.argument out.mem (verifySP + 64) 64) ∧
      returnedTest y = true ∧ Script.scriptCheck .none signedCoins 2 f.tx = true := by
  intro f
  let _ := Core.Legacy.caller f.tx 2 f.coin
  obtain ⟨parsed, last, single, missing⟩ := signedSingle_fields
  obtain ⟨a, c, pair, first, second, lo, hi⟩ := signedSingle_fields32
  obtain ⟨array, ptr, address, _, v, x, t, d, y, route⟩ :=
    (reachLegacySingle f.limits f.selected f.seq f.pk f.size f.same f.good
      last single missing).witness
  obtain ⟨k, all⟩ := route.parsePair f.size (f.seq.bounds f.signature (by simp)).2 f.good
    parsed.1 pair first second lo hi rep
  obtain ⟨b, e, w, q, s, u, out, call, pub, entry, init, zero, request, reply, ok, pk⟩ :=
    all.witness
  have spent : signedCoins[2]? = some f.coin := rfl
  have matchTest := route.agrees rfl f.selected spent f.seq f.pk f.size f.same f.good
  exact ⟨a, c, array, ptr, address, v, x, t, d, y, k, b, e, w, q, s, u, out,
    pair, route, call, pub, entry, init, zero, request, request.request.bytes, reply,
    ok, ok.test.pc, ok.result, pk, ok.compact, matchTest.trans signedSingle_accepts,
    signedSingle_accepts⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
