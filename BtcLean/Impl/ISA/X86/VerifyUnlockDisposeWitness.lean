import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeReach

/-!
  # A complete x86-64 legacy rejection witness

  The earlier response sequences and both parser contracts are
  inhabited. Extract a single chain of states from the reached
  hash call through the same checker back to the public caller.

  Checked claims:
  * The final return has RAX zero, error 2 and the original link.
  * The independent Script check rejects the same selected input.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word readLE)

set_option maxRecDepth 65536

variable {hash : List UInt8} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8}

open BtcLean.Secp256k1 (Point)

variable {block : BtcLean.Block} {coins : List Coin} {sigToken keyToken : Script.Token}
  {encode : Point → Vector UInt8 64} {verdict : Bool}

/-- One concrete run uses the same returned states at the hash,
public key verifier, transaction checker and final verifier. -/
structure SingleRejection (encode : Point → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (out : State) : Prop where
  /-- The two continuations meet at the actual verifier failure. -/
  path : letI := Core.Legacy.caller tx i coin
         ∃ array ptr address v u t d y k b z,
           LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y ∧
           EmptyReturn encode signature key y k b z ∧
           PublicRejection hash signature key ptr address array method v u t z out
  /-- The retired public RET reaches the original caller with error 2. -/
  result : out.pc = 0x5000 ∧ out.regs 0 = 0 ∧
    (readLE out.mem (registers 9) 4).truncate 32 = 2

/-- The admitted comparison and parser sequences supply an actual
public return, with both local continuations starting at their
respective returned states. -/
theorem RejectsSingle.witness
    (h : RejectsSingle encode tx i input coin hash sigToken keyToken method false) :
    ∃ out, SingleRejection encode tx i coin hash sigToken.data keyToken.data method out := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, y, k, run, verify, tail⟩ :=
    ComparedThrough.witness h
  obtain ⟨b, z, parsed⟩ := verify.witness
  obtain ⟨out, called, result⟩ := tail.witness parsed.2.2.1
  exact ⟨out, ⟨array, ptr, address, v, u, t, d, y, k, b, z, run, parsed, called⟩, result⟩

/-- One complete checked rejection for the selected input returns
zero with error 2 and agrees with its independent Script check. -/
theorem existsSingleRejection_of_weight (encode : Point → Vector UInt8 64)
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
    ∃ out, SingleRejection encode tx i coin hash sigToken.data keyToken.data method out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 ∧
      Script.scriptCheck .none coins i tx = false := by
  obtain ⟨failed, path⟩ := rejectSingle_of_weight encode weight member orderedCoins selected
    spent seq pk size same good last single missing rejected
  rw [failed] at path
  obtain ⟨out, answered⟩ := path.witness
  exact ⟨out, answered, answered.result.1, answered.result.2.1, answered.result.2.2, failed⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
