import BtcLean.Impl.ISA.Spend.KeyHashPublicVerdicts
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortAll
import BtcLean.Impl.ISA.X86.VerifyUnlockTinyWitness
import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicRV64
import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicX86

/-!
  # Four public returns for SIGHASH_ALL

  The two machines derive the same 32-byte compact fields from
  the original DER. The btcd callers retain their own parser and
  error interfaces.

  Checked claims:
  * Both public error tests agree with both Core result registers.
  * Every Core x86-64 scratch choice has a corresponding public return.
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
def AllShortRuns (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (p q : Nat)
    (verdict : Bool) : Prop :=
  RVOrdinaryExecute tx i input hash signature key 1 verdict ∧
  XOrdinaryExecute tx i input hash signature key 1 verdict ∧
  RV64.VerifySplitFixture.KeyHash.Short.PublicAll encode sig tx i input coin hash
    signature key left right p q verdict ∧
  X86.Verify.SequencePool.KeyHash.PublicAll encode sig tx i input coin hash
    signature key (compactField left) (compactField right) verdict

/-- The four returned states belong to these precise caller paths,
with the result and status read back from those same states. -/
def AllShortReadbacks (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (left right : List UInt8) (p q : Nat)
    (verdict : Bool) : Prop :=
  ∃ rv x rc,
    RVOrdinaryPath tx i input hash signature key 1 verdict rv ∧
    XOrdinaryPath tx i input hash signature key 1 verdict x ∧
    RV64.VerifySplitFixture.KeyHash.Short.AllReturn encode sig tx i coin hash
      signature.data key.data left right p q verdict rc ∧
    ∀ choices : LegacyScratch, ∃ xc,
      X86.Verify.SequencePool.KeyHash.AllPairResult encode sig tx i input coin hash
        signature.data key.data (compactField left) (compactField right) choices verdict xc ∧
      PublicVerdicts tx i input hash verdict rv x rc xc

/-- The admitted service replies witness all four paths for SIGHASH_ALL.
Both btcd error tests and both Core results give the same verdict. -/
theorem AllShortRuns.witness
    (runs : AllShortRuns encode sig tx i input coin hash signature key left right p q verdict)
    (good : keyParses key.data = true) :
    AllShortReadbacks encode sig tx i input coin hash signature key left right p q verdict := by
  obtain ⟨rv, pathR, retR, _, heldR⟩ := runs.1.witness good
  obtain ⟨x, pathX, retX, nilX, heldX⟩ := runs.2.1.witness good
  obtain ⟨rc, pathC, result⟩ := runs.2.2.1.witness
  refine ⟨rv, x, rc, pathR, pathX, pathC, ?_⟩
  intro choices
  obtain ⟨xc, pathD, pc, bit, error⟩ := runs.2.2.2.witness choices
  exact ⟨xc, pathD,
    .ofReturns retR retX nilX heldR heldX result pc pathD.restored bit error⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
