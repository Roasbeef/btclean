import BtcLean.Impl.ISA.Spend.KeyHashParseExitRV64
import BtcLean.Impl.ISA.Spend.KeyHashParseExitX86
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeWitness

/-!
  # Four public returns after a legacy SINGLE parser failure

  The key matches the locking script and has a supported SEC1
  tag and length. The two Go executions reject before hashing.
  The two Core executions reach the missing-output hash return
  and then reject during public key or signature parsing.

  Checked claims:
  * The four executions use the same selected input and spent coin.
  * The public returns agree with the independent Script rejection.
  * All four observations have concrete witnesses with checked return instructions.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.ISA.EvalImages

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin}
  {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The two btcd paths and both Core paths return the stated
verdict for the same selected P2PKH input and hash method. -/
def SingleRejections (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (method : UInt8) (verdict : Bool) : Prop :=
  RVParseRejects tx i input hash signature key verdict ∧
  XParseRejects tx i input hash signature key verdict ∧
  RV64.VerifySplitFixture.KeyHash.RejectsSingle encode tx i input coin hash
    signature key method verdict ∧
  X86.Verify.SequencePool.KeyHash.RejectsSingle encode tx i input coin hash
    signature key method verdict

/-- For a recognized matching key and a missing SINGLE output, a
failed key parse or empty DER body forces the independent Script
check and all four linked public returns to reject. -/
theorem reject_single_four_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (bad : keyParses key.data = false ∨ signature.data.dropLast = []) :
    scriptCheck .none coins i tx = false ∧
      SingleRejections encode tx i input coin hash signature key method
        (scriptCheck .none coins i tx) := by
  have failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false :=
    bad.imp_right fun empty => by rw [empty]; rfl
  obtain ⟨check, rv⟩ := rvParseReject_of_weight weight member ordered selected spent seq pk size
    same failed
  exact ⟨check, rv, (xParseReject_of_weight weight member ordered selected spent seq pk size
    same failed).2, (RV64.VerifySplitFixture.KeyHash.rejectSingle_of_weight encode weight member
      ordered selected spent seq pk size same shape last single missing bad).2,
    (X86.Verify.SequencePool.KeyHash.rejectSingle_of_weight encode weight member ordered selected
      spent seq pk size same shape last single missing bad).2⟩

/-- The two btcd nil tests and both Core result registers read
false, with error two in both Core error slots. Each observation
comes with the checked public return that produced it. -/
def SingleRejectReadbacks (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (method : UInt8) : Prop :=
  ∃ (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State),
    RVParseExit tx i input hash false rv ∧ XParseExit tx i input hash false x ∧
    (∃ ptr address array s, RV64.VerifySplitFixture.KeyHash.SingleRejection encode tx i coin
      hash signature.data key.data method ptr address array s rc) ∧
    X86.Verify.SequencePool.KeyHash.SingleRejection encode tx i coin hash
      signature.data key.data method xc ∧
    (rv.regs 10 == 0) = false ∧ (x.regs 0 == 0) = false ∧
    rc.pc = 0x6200 ∧ rc.regs 10 = 0 ∧ (Btcd.RiscV.readLE rc.mem 0x4000 4).truncate 32 = 2 ∧
    xc.pc = 0x5000 ∧ xc.regs 0 = 0 ∧
    (Btcd.RiscV.readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 = 2

/-- The universal rejection paths include four actual returns
whose result registers and error slots all indicate rejection. -/
theorem SingleRejections.witness
    (h : SingleRejections encode tx i input coin hash signature key method false)
    (shape : HasKeyShape key.data) :
    SingleRejectReadbacks encode tx i input coin hash signature key method := by
  obtain ⟨rv, r, rq⟩ := h.1.witness
  obtain ⟨x, xret, xq⟩ := h.2.1.witness
  obtain ⟨ptr, address, array, s, rc, rcRet⟩ := h.2.2.1.witness shape
  obtain ⟨xc, xcRet⟩ := h.2.2.2.witness
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pc, _, value, error, _⟩ :=
    rcRet
  exact ⟨rv, x, rc, xc, r, xret, ⟨ptr, address, array, s, rcRet⟩, xcRet, rq, xq,
    pc, value, error, xcRet.result⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
