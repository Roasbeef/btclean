import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Image

/-!
  # The Core consensus word in the RV64 encoding check

  The method and scalar values play no part in selecting the
  encoding rule. The original vector length and DERSIG bit suffice.

  Checked claims:
  * Both policy masks are clear and DERSIG is bit two.
  * The two results coincide with the independent interpreter.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}

open BtcLean.Script BtcLean.Script.Interpreter

/-- The register carries all seven Core consensus flags. -/
def argument (f : Flags) : Word := (Spend.coreFlagWord f).zeroExtend 64

/-- Only DERSIG can enable the strict call. LOW_S and STRICTENC
are clear. Both forms of extending the argument agree. -/
theorem masks (f : Flags) :
    argument f &&& 14 = (if f.derSig then 4 else 0) ∧
    argument f &&& 8 = 0 ∧ argument f &&& 2 = 0 ∧
    (Spend.coreFlagWord f).signExtend 64 = argument f := by
  cases f
  decide +revert +kernel

/-- Empty vectors skip the strict call under every flag word. -/
def required (f : Flags) (n : Nat) : Bool := f.derSig && n != 0

/-- A strict call uses the independent BIP66 test. All other
vectors pass this check and still need signature verification. -/
def allowed (f : Flags) (xs : List UInt8) : Bool :=
  if required f xs.length then Der.isValidSignatureEncoding xs else true

/-- Core's two possible results correspond exactly to success
and the independent interpreter's signature encoding error. -/
theorem rule_result (f : Flags) (xs : List UInt8) :
    checkSignatureEncoding f xs =
      if allowed f xs then .ok () else .error .sigDer := by
  rw [checkSignatureEncoding, isValidSignatureEncoding_eq_der]
  cases xs <;> simp [allowed, required]
  split <;> simp_all

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
