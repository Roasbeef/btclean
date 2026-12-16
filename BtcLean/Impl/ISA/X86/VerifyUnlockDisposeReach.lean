import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeFinish
import BtcLean.Impl.ISA.X86.VerifyUnlockDerReach
import BtcLean.Impl.ISA.X86.VerifyUnlockParserReach

/-!
  # The selected x86-64 legacy failure reaches VerifyScript

  A recognized key can fail SEC1. If it succeeds and the signature
  has only its method byte, the linked DER parser rejects the empty
  input. Each path supplies the same continuation at the checker.

  Checked claims:
  * Both parser outcomes reach the original public return for every
    earlier comparison and hash response and every admitted parser reply.
  * The independent clear-flags verdict for that very input is false.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

set_option maxRecDepth 65536

variable {hash : List UInt8} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8}

open BtcLean.Secp256k1 (Point)

variable {block : BtcLean.Block} {coins : List Coin} {sigToken keyToken : Script.Token}
  {encode : Point → Vector UInt8 64} {verdict : Bool}

/-- Each admitted path reaches the same input's hash return, an
inhabited parser sequence and a checked public rejection continuation. -/
def RejectsSingle (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Script.Token)
    (method : UInt8) (verdict : Bool) : Prop :=
  letI := Core.Legacy.caller tx i coin
  ComparedThrough input.scriptSig.code.val hash signature.data key.data
    (fun array ptr address _ target u => ∃ t d y k,
      LegacyHashReturn tx i coin hash signature.data key.data ptr address array
        method target u t d y ∧
      EmptyVerified encode signature.data key.data y k ∧
      RejectedAfter hash signature.data key.data ptr address array method target u t y verdict)

/-- With a missing SINGLE output, either a failed SEC1 parse or an
empty shortened signature makes VerifyScript and Script both reject
the same selected input, including for every matching parser response. -/
theorem rejectSingle_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (rejected : Spend.keyParses keyToken.data = false ∨ sigToken.data.dropLast = []) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectsSingle encode tx i input coin hash sigToken keyToken method
        (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  have before : ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ t d y k,
        LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d y ∧
        EmptyVerified encode sigToken.data keyToken.data y k ∧
        Script.scriptCheck .none coins i tx = false) := by
    rcases rejected with bad | empty
    · apply (reachFailedPublic_of_weight encode weight member orderedCoins selected spent
        seq pk size same good last single missing bad).extend
      intro array ptr address fresh call result target invoked prior u site released
      rintro ⟨t, d, y, k, route, request, existsReply, all, verdict⟩
      exact ⟨t, d, y, k, route,
        ⟨request, existsReply, fun b reply => .inl ⟨bad, all b reply⟩⟩, verdict⟩
    exact reachEmptyPublic_of_weight encode weight member orderedCoins selected spent
      seq pk size same good last single missing empty
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, verdict⟩ := before.witness
  refine ⟨verdict, ?_⟩
  apply before.extend
  intro array ptr address fresh call result target invoked prior u site released
  rintro ⟨t, d, y, k, route, parser, failed⟩
  refine ⟨t, d, y, k, route, parser, ?_⟩
  rw [failed]
  exact route.reject site.prior size (seq.bounds sigToken (by simp)).2 good

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
