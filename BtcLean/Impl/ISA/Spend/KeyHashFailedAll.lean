import BtcLean.Impl.ISA.Spend.KeyHashFourObserved
import BtcLean.Impl.ISA.Spend.KeyHashAllRejections

/-!
  # SIGHASH_ALL parser failures at the public callers

  A matching key can fail the SEC1 parse even if its tag and
  length are recognized. A method byte by itself also leaves no
  DER body. The reached returns retain the actual error paths.

  Checked claims:
  * Both Core frames and both btcd interfaces survive the same rejection.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {encode : Point → Vector UInt8 64}

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

set_option maxRecDepth 65536


/-- The two Go parser errors and the two measured Core parser
returns refer to the same selected public calls. -/
def AllFailedPaths (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (choices : LegacyScratch) (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State)
    (xc : X86.State) : Prop :=
  AllRejections encode tx i input coin hash signature key false ∧
    RVParseExit tx i input hash false rv ∧ XParseExit tx i input hash false x ∧
    RV64.VerifySplitFixture.KeyHash.LegacyWriter.AllRejection encode tx i coin hash
      signature.data key.data rc ∧
    X86.Verify.SequencePool.KeyHash.AllRejection encode tx i input coin hash
      signature.data key.data choices xc

/-- Every choice of writer scratch admits a joint rejection
at all four public callers, with both Core frames restored. -/
theorem AllRejections.returned
    (runs : AllRejections encode tx i input coin hash signature key false)
    (shape : HasKeyShape key.data) (choices : LegacyScratch) :
    ∃ rv x rc xc, AllFailedPaths encode tx i input coin hash signature key choices
        rv x rc xc ∧ PublicVerdicts tx i input hash false rv x rc xc := by
  obtain ⟨rv, x, rc, r, t, _, _, _, _, path, kept, pc, bit, status, rest⟩ :=
    runs.witness shape
  obtain ⟨xc, endAt, tls, saved, xpc, value, code⟩ := rest choices
  exact ⟨rv, x, rc, xc, ⟨runs, r, t, path, endAt⟩,
    .ofParse r t ⟨pc, kept, bit, status⟩ ⟨xpc, tls, saved, value, code⟩⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
