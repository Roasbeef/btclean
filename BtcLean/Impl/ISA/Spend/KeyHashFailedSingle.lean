import BtcLean.Impl.ISA.Spend.KeyHashFourObserved
import BtcLean.Impl.ISA.Spend.KeyHashSingleRejections

/-!
  # Missing-output SINGLE parser failures at the public callers

  A matching key can fail the SEC1 parse even if its tag and
  length are recognized. A method byte by itself also leaves no
  DER body. The reached returns retain the actual error paths.

  Checked claims:
  * Both Core frames and both btcd interfaces survive the same rejection.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1

variable {encode : Point → Vector UInt8 64}

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

set_option maxRecDepth 65536


/-- The two Go parser errors and the two measured Core parser
returns refer to the same selected public calls. -/
def SingleFailedPaths (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) (method : UInt8)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State)
    (xc : X86.State) : Prop :=
  SingleRejections encode tx i input coin hash signature key method false ∧
    RVParseExit tx i input hash false rv ∧ XParseExit tx i input hash false x ∧
    (∃ ptr address array s, RV64.VerifySplitFixture.KeyHash.SingleRejection encode tx i coin
      hash signature.data key.data method ptr address array s rc) ∧
    X86.Verify.SequencePool.KeyHash.SingleRejection encode tx i coin hash
      signature.data key.data method xc

/-- The missing-output digest admits a joint rejection
at all four public callers, with both Core frames restored. -/
theorem SingleRejections.returned
    (runs : SingleRejections encode tx i input coin hash signature key method false)
    (shape : HasKeyShape key.data) :
    ∃ rv x rc xc, SingleFailedPaths encode tx i input coin hash signature key method
        rv x rc xc ∧ PublicVerdicts tx i input hash false rv x rc xc := by
  obtain ⟨rv, x, rc, xc, r, t, pathR, pathX, _, _, pc, bit, status, xpc, value, code⟩ :=
    runs.witness shape
  have kept : RV64.GetOp.Restored RV64.VerifySequenceFixture.regs rc.regs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      restored, _⟩ := pathR
    exact restored
  have saved : xc.fsBase = 0x6000 ∧ X86.GetOp.Restored X86.Verify.SequencePool.registers
      xc.regs := by
    let _ := Core.Legacy.caller tx i coin
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dec⟩ := pathX.path
    exact ⟨dec.2.1, dec.2.2.1⟩
  exact ⟨rv, x, rc, xc, ⟨runs, r, t, pathR, pathX⟩,
    .ofParse r t ⟨pc, kept, bit, status⟩ ⟨xpc, saved.1, saved.2, value, code⟩⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
