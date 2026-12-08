import Txscript.Engine.Sig.Go.Deps
import Txscript.Sighash.TaprootSighash

/-!
  # The further dependencies of the tapscript signature triples

  The tapscript path of the signature handlers reaches
  `calcTaprootSignatureHashRaw`, which reads four package variables that the
  legacy path does not: `errInvalidTaprootSigHashType`,
  `errSigHashSingleNoOutput`, `chainhash.TagTapSighash` and the tag's bytes.
  `TapSigDeps` takes their values alongside `SigDeps`; nothing here is an
  `axiom`.

  `ownTapGlobals` bundles their read-only points-to facts. It is a
  precondition of the handler triples (taken from the extras' package
  context, `ExtrasRep.ctx`), never a closed hypothesis. Three fields
  say that the three error values the sighash can
  return (`errSigHashInputIndex` included) are non-nil (`errors.New`
  values).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (ofU8)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]
variable {FL : IProp GF}

/-- The package variables the Taproot signature hash reads besides
`binary.LittleEndian` and `errSigHashInputIndex`, read-only:
`errInvalidTaprootSigHashType`, `errSigHashSingleNoOutput`,
`chainhash.TagTapSighash` and the tag's bytes. -/
noncomputable def ownTapGlobals (errType errSingle : GoInterface) (stag : GoSlice) : IProp GF :=
  iprop(globalAddr txscript.v2.errInvalidTaprootSigHashType ↦□ errType ∗
    globalAddr txscript.v2.errSigHashSingleNoOutput ↦□ errSingle ∗
    globalAddr chainhash.v2.TagTapSighash ↦□ stag ∗
    stag ↦*□ ofU8 TxscriptSighash.tapSighashTag)

/-- The Taproot globals' ownership is persistent. -/
instance ownTapGlobals_persistent (errType errSingle : GoInterface) (stag : GoSlice) :
    Persistent (ownTapGlobals GF errType errSingle stag) := by
  unfold ownTapGlobals; infer_instance

/-- **The further dependencies of the tapscript signature handlers** (module
header). -/
structure TapSigDeps (D : SigDeps GF FL) where
  /-- The value of `errInvalidTaprootSigHashType`. -/
  errType : GoInterface
  /-- The value of `errSigHashSingleNoOutput`. -/
  errSingle : GoInterface
  /-- The value of `chainhash.TagTapSighash`. -/
  stag : GoSlice
  /-- `errInvalidTaprootSigHashType` is a non-nil error. -/
  errType_ne_nil : errType ≠ interface.nil
  /-- `errSigHashSingleNoOutput` is a non-nil error. -/
  errSingle_ne_nil : errSingle ≠ interface.nil
  /-- `errSigHashInputIndex` (`SigDeps.errIdx`) is a non-nil error. -/
  errIdx_ne_nil : D.errIdx ≠ interface.nil

end

end Sig
end TxscriptEngine
end Perennial
