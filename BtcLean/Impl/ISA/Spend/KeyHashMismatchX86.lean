import BtcLean.Impl.ISA.Spend.KeyHashRejectX86

/-!
  # x86-64 btcd return on a key hash mismatch

  A mismatch exits at OP_EQUALVERIFY. This path needs the
  script slices and the constructor index. It never reaches
  the signature verifier or the transaction writer.

  Checked claims:
  * The public error interface comes from the checked comparison path.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open RV64.EngineWitness (old live window)

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}

set_option maxRecDepth 65536

open Btcd.RiscV (Memory)
open X86.EngineWitness X86.EngineWitness.KeyHash

variable {count : Nat} {sig : List UInt8}

/-- The digest mismatch reaches the checked error branch, the
step and Execute returns, and the caller with error 21. -/
def XMismatchExit (i count : Nat) (sig hash : List UInt8) (signature key : Token)
    (verdict : Bool) (final : X86.State) : Prop :=
  let m := DigestLayout.memory i count sig (payToPubKeyHashScript hash)
  ∃ u y result left right, VerifiedEqual m sig hash signature key u y left right ∧
    EqualReturns y result ∧ EqualRejected m result final ∧ (final.regs 0 == 0) = verdict

/-- One choice of the admitted hash and error scratch bytes
reaches the public caller with the same interface result. -/
theorem XRejects.witness (run : XRejects i count sig hash signature key verdict) :
    ∃ final, XMismatchExit i count sig hash signature key verdict final ∧
      final.pc = 0x5000 ∧ (final.regs 0 == 0) = verdict := by
  let scratch : Memory := fun _ => 0
  obtain ⟨_, _, _, _, _, _, _, _, _, first⟩ := run
  obtain ⟨_, _, _, _, _, second⟩ := first scratch
  obtain ⟨_, _, _, _, _, third⟩ := second scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ready⟩ := third scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, equal⟩ := ready
  obtain ⟨_, _, _, u, _, _, finish⟩ := equal
  obtain ⟨y, result, final, verified, back, err, observed⟩ := finish scratch scratch
  exact ⟨final, ⟨u, y, result, scratch, scratch, verified, back, err, observed⟩,
    err.2.1, observed⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
