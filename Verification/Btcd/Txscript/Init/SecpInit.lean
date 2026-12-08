import Txscript.Crypto.Secp.Goose
import Txscript.Crypto.Secp.SchnorrArith
import Txscript.Crypto.Secp.BytePointsState

/-!
  # The package initialisation of `errSchnorrSTooBig` and the byte-point globals

  `generate_secp.py` adds `spendPathSchnorrInit` to its translated copy of
  scriptcrypto: the store `errSchnorrSTooBig = secpschnorr.Error{...}` with
  the variable's initialiser expression copied verbatim. It also emits
  `Alloc.lean`, the allocation steps of `errSchnorrSTooBig` and of
  secp256k1/v4's `s256BytePointsData` and `s256BytePointsOnce`, copied from
  Goose's `initialize'`. The last two are declared without an initialiser,
  secp256k1/v4's `initialize'` stores neither, and no non-test Go file of
  secp256k1/v4 declares a `func init()` (all three checked by the
  generator), so their allocation is all that Go's package initialisation
  does for them: `s256BytePointsData` is the nil pointer and
  `s256BytePointsOnce` the zero `sync.Once`.

  The proofs here run those translated functions. `spendPathInit`
  (`SpendPath.lean`) calls them, so the composition theorems no longer take
  the three variables in their precondition.

  Checked claims:
  * `wpSecpAlloc`: secp256k1/v4's allocation leaves `s256BytePointsData`
    the nil pointer and `s256BytePointsOnce` the zero `sync.Once`.
  * `wpSchnorrAlloc`: scriptcrypto's allocation leaves `errSchnorrSTooBig`
    zero-valued.
  * `wpSchnorrVarsInit`: from the zero-valued variable, `spendPathSchnorrInit()`
    leaves `errSchnorrSTooBig` holding `errSTooBigVal`, the `Error` value of
    the Go initialiser.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.txscript.v2.internal
open github_com.decred.dcrd.dcrec

namespace TxscriptInit

/-- The value of `errSchnorrSTooBig`'s Go initialiser: an `Error` whose `Err` is the
`ErrorKind` `ErrSigSTooBig` as an `error` and whose `Description` is
`"invalid signature: s >= group order"`. -/
noncomputable def errSTooBigVal [GooseExts] [GoGlobalContext] : secp256k1.v4.schnorr.Error :=
  { Err' := interface.mkOk secp256k1.v4.schnorr.ErrorKind.ty #(go!"ErrSigSTooBig" : GoString)
    Description' := go!"invalid signature: s >= group order" }

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- secp256k1/v4's `spendPathAlloc` allocates `s256BytePointsData`, holding the nil pointer,
and `s256BytePointsOnce`, holding the zero `sync.Once`. -/
theorem wpSecpAlloc [sync.Assumptions] :
    {{ (True : IProp GF) }} (App (Val secp256k1.v4.spendPathAlloc) (Val #()))
    {{ RET #(); globalAddr secp256k1.v4.s256BytePointsData ↦ (zero_val Loc) ∗
        globalAddr secp256k1.v4.s256BytePointsOnce ↦ (zero_val sync.Once) }} := by
  wp_start
  wp_apply (wp_GlobalAlloc (V := Loc) _ _) as H1
  wp_apply (wp_GlobalAlloc (V := sync.Once) _ _) as H2
  iapply HΦ
  iframe

variable [secp256k1.v4.schnorr.Error.TypeAssumptions]

/-- scriptcrypto's `spendPathSchnorrAlloc` allocates `errSchnorrSTooBig`, zero-valued. -/
theorem wpSchnorrAlloc :
    {{ (True : IProp GF) }} (App (Val scriptcrypto.spendPathSchnorrAlloc) (Val #()))
    {{ RET #(); globalAddr scriptcrypto.errSchnorrSTooBig ↦
        (zero_val secp256k1.v4.schnorr.Error) }} := by
  wp_start
  wp_apply (wp_GlobalAlloc (V := secp256k1.v4.schnorr.Error) _ _) as H
  iapply HΦ $$ H

variable [secp256k1.v4.schnorr.ErrorKind.TypeAssumptions]

/-- From the zero-valued variable, scriptcrypto's `spendPathSchnorrInit()` leaves
`errSchnorrSTooBig` holding `errSTooBigVal`. -/
theorem wpSchnorrVarsInit
    [FuncUnfold scriptcrypto.spendPathSchnorrInit [] scriptcrypto.spendPathSchnorrInit.impl] :
    {{ (globalAddr scriptcrypto.errSchnorrSTooBig ↦ (zero_val secp256k1.v4.schnorr.Error) :
        IProp GF) }}
      (App (Val #(functions scriptcrypto.spendPathSchnorrInit [])) (Val #()))
    {{ RET #(); globalAddr scriptcrypto.errSchnorrSTooBig ↦ errSTooBigVal }} := by
  wp_start as H
  wp_auto
  iapply HΦ
  iExactEq H
  rfl

end

end TxscriptInit
end Perennial
