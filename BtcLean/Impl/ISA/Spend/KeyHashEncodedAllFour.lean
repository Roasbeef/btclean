import BtcLean.Impl.ISA.Spend.KeyHashPublicVerdicts
import BtcLean.Impl.ISA.Spend.KeyHashGoResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictAll
import BtcLean.Impl.ISA.X86.VerifyUnlockStrictAllWitness

/-!
  # SIGHASH_ALL with all strict scalar values

  Both clients can reject the same strict input at different
  stages. The returned states record the reached path of each
  client under its own service contracts.

  Checked claims:
  * The four public results agree, including for zero and overflowing scalars.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (StrictFields Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The two Go parsers select their actual path. Both Core
verifiers retain the significant digits from the same original DER
and handle scalar range failures in the linked caller. -/
def AllEncodedRuns (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (p q : Nat)
    (verdict : Bool) : Prop :=
  BothGo tx i input hash signature key 1 verdict ∧
  RV64.VerifySplitFixture.KeyHash.Strict.PublicAll encode sig tx i input coin hash
    signature key left right p q verdict ∧
  X86.Verify.SequencePool.KeyHash.PublicFieldsAll encode sig tx i input coin hash
    signature key left right verdict

/-- The four actual caller states give the same verdict, even when
btcd rejects before hashing and Core reaches the ECDSA call. -/
def AllEncodedReadbacks (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (p q : Nat)
    (verdict : Bool) : Prop :=
  ∃ rv x rc, GoResult tx i input hash signature key 1 verdict rv x ∧
    RV64.VerifySplitFixture.KeyHash.Strict.AllReturn encode sig tx i coin hash
      signature.data key.data left right p q verdict rc ∧
    ∀ choices : LegacyScratch, ∃ xc,
      X86.Verify.SequencePool.KeyHash.AllFieldsResult encode sig tx i input coin hash
        signature.data key.data left right choices verdict xc ∧
      PublicVerdicts tx i input hash verdict rv x rc xc

/-- Each admitted public result for SIGHASH_ALL
has concrete caller paths exposing the same Boolean and status. -/
theorem AllEncodedRuns.witness
    (runs : AllEncodedRuns encode sig tx i input coin hash signature key
      left right p q verdict) :
    AllEncodedReadbacks encode sig tx i input coin hash signature key
      left right p q verdict := by
  obtain ⟨rv, x, returned⟩ := runs.1.witness
  obtain ⟨rc, pathR, result⟩ := runs.2.1.witness
  refine ⟨rv, x, rc, returned, pathR, ?_⟩
  intro choices
  obtain ⟨xc, pathX, pc, bit, error⟩ := runs.2.2.witness choices
  exact ⟨xc, pathX,
    .ofReturns returned.rvGo returned.xGo returned.nil.2
      (fun ok => (returned.accepted ok).1) (fun ok => (returned.accepted ok).2)
      result pc pathX.restored bit error⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
