import BtcLean.Impl.ISA.Spend.KeyHashPublicVerdicts
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortSingle
import BtcLean.Impl.ISA.X86.VerifyUnlockTinyWitness
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicRV64
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicX86

/-!
  # Four public returns for the missing SINGLE output

  The two machines derive the same 32-byte compact fields from
  the original DER. The btcd callers retain their own parser and
  error interfaces.

  Checked claims:
  * Both public error tests agree with both Core result registers.
  * The missing-output path includes the four reached states.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (ShortPair Faithful compactField)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The four public calls share the selected input, key and signature.
Both Core verifiers use the same compact values from the measured fields. -/
def SingleShortRuns (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (left right : List UInt8) (p q : Nat)
    (verdict : Bool) : Prop :=
  RVLegacyExecute tx i input hash signature key method verdict ∧
  XLegacyExecute tx i input hash signature key method verdict ∧
  RV64.VerifySplitFixture.KeyHash.Short.PublicSingle encode sig tx i input coin hash
    signature key method left right p q verdict ∧
  X86.Verify.SequencePool.KeyHash.PublicSingle encode sig tx i input coin hash
    signature key method (compactField left) (compactField right) verdict

/-- The four returned states belong to these precise caller paths,
with the result and status read back from those same states. -/
def SingleShortReadbacks (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (left right : List UInt8) (p q : Nat)
    (verdict : Bool) : Prop :=
  ∃ rv x rc xc,
    RVExecutePath tx i input hash signature key method verdict rv ∧
    XExecutePath tx i input hash signature key method verdict x ∧
    RV64.VerifySplitFixture.KeyHash.Short.SingleReturn encode sig tx i coin hash
      signature.data key.data method left right p q verdict rc ∧
    X86.Verify.SequencePool.KeyHash.SinglePairResult encode sig tx i coin hash
      signature.data key.data method (compactField left) (compactField right) verdict xc ∧
    PublicVerdicts tx i input hash verdict rv x rc xc

/-- The admitted service replies witness all four paths for the missing SINGLE output.
Both btcd error tests and both Core results give the same verdict. -/
theorem SingleShortRuns.witness
    (runs : SingleShortRuns encode sig tx i input coin hash signature key method
      left right p q verdict)
    (good : keyParses key.data = true) :
    SingleShortReadbacks encode sig tx i input coin hash signature key method
      left right p q verdict := by
  obtain ⟨rv, pathR, retR, heldR⟩ := runs.1.witness good
  obtain ⟨x, pathX, retX, nilX, heldX⟩ := runs.2.1.witness good
  obtain ⟨rc, pathC, result⟩ := runs.2.2.1.witness
  obtain ⟨xc, pathD, pc, bit, error⟩ := runs.2.2.2.witness
  exact ⟨rv, x, rc, xc, pathR, pathX, pathC, pathD,
    .ofReturns retR retX nilX heldR heldX result pc pathD.restored bit error⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
