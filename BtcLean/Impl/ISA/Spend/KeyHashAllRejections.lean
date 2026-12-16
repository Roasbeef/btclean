import BtcLean.Impl.ISA.Spend.KeyHashParseExitRV64
import BtcLean.Impl.ISA.Spend.KeyHashParseExitX86
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterRejectWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockAllRejection

/-!
  # Four returns for an ordinary input that fails a parser

  The btcd checks parse the signature and public key before
  signing. Both Core checks compute the signing message and return
  its digest first. The same parser failure suffices on either path.
  The transaction and the commitment are shared by all four calls.

  Checked claims:
  * All four public paths reject in agreement with the independent Script check.
  * Both Go errors and both Core result registers and status words report failure.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {block : BtcLean.Block} {encode : Point → Vector UInt8 64}


set_option maxRecDepth 65536

/-- Both btcd executions and both Core verifiers reach their public
return paths for the same parser failure and indicated verdict. -/
def AllRejections (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (verdict : Bool) : Prop :=
  RVParseRejects tx i input hash signature key verdict ∧
    XParseRejects tx i input hash signature key verdict ∧
    RV64.VerifySplitFixture.KeyHash.LegacyWriter.RejectsAll encode tx i input coin hash
      signature key verdict ∧
    X86.Verify.SequencePool.KeyHash.RejectsAll encode tx i input coin hash signature key verdict

/-- For a matching recognized key and a method-one signature,
a failed key parse or empty DER body forces all four linked public
calls to reject, in agreement with Script on the selected input. -/
theorem reject_all_four_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : HasKeyShape key.data) (last : signature.data.getLast? = some 1)
    (bad : keyParses key.data = false ∨ signature.data.dropLast = []) :
    scriptCheck .none coins i tx = false ∧
      AllRejections encode tx i input coin hash signature key (scriptCheck .none coins i tx) := by
  have failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false :=
    bad.imp_right fun empty => by rw [empty]; rfl
  obtain ⟨check, rv⟩ := rvParseReject_of_weight weight member ordered selected spent seq pk size
    same failed
  exact ⟨check, rv, (xParseReject_of_weight weight member ordered selected spent seq pk size
      same failed).2,
    (RV64.VerifySplitFixture.KeyHash.LegacyWriter.rejectAll_of_weight encode weight member
      ordered selected spent seq pk size same shape last bad).2,
    (X86.Verify.SequencePool.KeyHash.rejectAll_of_weight encode weight member ordered selected
      spent seq pk size same shape last bad).2⟩

/-- At the four reached returns both Go error interfaces are non-nil
and both Core callers recover their registers, zero and status two. -/
def AllRejectReadbacks (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  ∃ (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State),
    RVParseExit tx i input hash false rv ∧ XParseExit tx i input hash false x ∧
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ (rv.regs 10 == 0) = false ∧ (x.regs 0 == 0) = false ∧
    RV64.VerifySplitFixture.KeyHash.LegacyWriter.AllRejection encode tx i coin hash
      signature.data key.data rc ∧
    RV64.GetOp.Restored RV64.VerifySequenceFixture.regs rc.regs ∧
    rc.pc = 0x6200 ∧ rc.regs 10 = 0 ∧ (Btcd.RiscV.readLE rc.mem 0x4000 4).truncate 32 = 2 ∧
    ∀ choices : LegacyScratch, ∃ xc : X86.State,
      X86.Verify.SequencePool.KeyHash.AllRejection encode tx i input coin hash
        signature.data key.data choices xc ∧
      xc.fsBase = 0x6000 ∧ X86.GetOp.Restored X86.Verify.SequencePool.registers xc.regs ∧
      xc.pc = 0x5000 ∧ xc.regs 0 = 0 ∧
      (Btcd.RiscV.readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 = 2

/-- The public failures admit joint witnesses for every family
of x86-64 writer scratch memories, with no success premise. -/
theorem AllRejections.witness
    (h : AllRejections encode tx i input coin hash signature key false)
    (shape : HasKeyShape key.data) :
    AllRejectReadbacks encode tx i input coin hash signature key := by
  obtain ⟨rv, r, rq⟩ := h.1.witness
  obtain ⟨x, xret, xq⟩ := h.2.1.witness
  obtain ⟨rc, rcRet⟩ := h.2.2.1.witness shape
  have rpc : rv.pc = 0x5000 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, back, _⟩ := r
    exact back.1
  have xpc : x.pc = 0x5000 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, back, _⟩ := xret
    exact back.1
  obtain ⟨pc, bit, status⟩ := rcRet.result
  refine ⟨rv, x, rc, r, xret, rpc, xpc, rq, xq, rcRet, rcRet.restored, pc, bit, status, ?_⟩
  intro choices
  obtain ⟨xc, ret⟩ := h.2.2.2.witness choices
  exact ⟨xc, ret, ret.restored.1, ret.restored.2, ret.result⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
