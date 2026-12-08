import Txscript.Init.SpendPath
import Txscript.Init.ScriptPkgs

/-!
  # The package state of the top-level theorems

  The top-level Go-source theorems take the package state the spend path
  reads as a persistent precondition, in two parts:

  * `SpendPathGlobals GF S`: what the translated package initialisation
    `spendPathInit` leaves for the values `S` it allocates
    (`wpSpendPathInit`). This includes `scriptcrypto.groupOrder` and
    chainhash's `TagBIP0340Challenge` and `TagTapTweak`, which
    `spendPathInit` allocates and initialises.
  * `ExtraPkgState GF`: the rest of the package state the spend path
    reads: `crypto/fips140`'s `enabled` (`Fips140EnabledInit`),
    `scriptcrypto.errSchnorrSTooBig` (`ErrSTooBigState`), and the
    `sync.Once` of the byte-point table (`TxscriptSecp.bytePointsState`).

  The composition theorems (`spendPathInit_newEngine_execute_any_scriptCheck`,
  `spendPathInit_validateInput`) run `enabled`'s initialiser and
  `spendPathInit()` before the spend path and start from `ExtraPkgInit GF`
  and the caller facts. `ExtraPkgInit` is Perennial's `isPkgInit` of `sync`,
  a ghost fact that owns no package variable. `enabled`'s initialiser
  establishes `Fips140EnabledInit`, and `wpSpendPathInit` establishes
  `SpendPathGlobals`, `errSchnorrSTooBig` holding `errSTooBigVal` (so
  `ErrSTooBigState`) and the zero-valued `s256BytePointsOnce` and
  `s256BytePointsData`, from which, with `isPkgInit` of `sync`,
  `TxscriptSecp.bytePointsOnce_init` gives `bytePointsState`.

  The precondition must not own a variable the composed program allocates,
  or the program's triple from it has only `False` as postcondition. The
  `GlobalAlloc`s of `crypto.fips140.enabled.init` and of `spendPathInit`
  (`wpWireAlloc`, `wpChainhashAlloc`, `wpScriptcryptoAlloc`,
  `wpTxscriptAlloc`, `wpRipemdAlloc`, `wpSha256Alloc`, `wpSecpAlloc`,
  `wpSchnorrAlloc` and the allocation of `binary.LittleEndian`) target
  `crypto/fips140.enabled`, wire's `littleEndian`, chainhash's seven tags
  and `precomputedTags`, `scriptcrypto.groupOrder`, `halfOrder`, the two
  tweak errors and `errSchnorrSTooBig`, txscript's eight variables, the four
  RIPEMD-160 tables, `_K`, secp256k1/v4's `s256BytePointsData` and
  `s256BytePointsOnce`, and `binary.LittleEndian`. `ExtraPkgInit` owns none
  of them.

  From the two parts the module derives the package fact `scriptPkgs` the
  triples below the top level take (`scriptPkgs_of`), and the pure facts
  the contract structures need (`SpendPathPure`, `spendPathPure_of`).

  Checked claims:
  * `extraPkgState_persistent`: `ExtraPkgState` is persistent.
  * `spendPathPure_of`: the globals give the two tweak errors at different
    pointers and the addresses of wire's `littleEndian` and of
    `binary.LittleEndian` not null.
  * `scriptPkgs_of`: the globals and `ExtraPkgState` give `scriptPkgs`.
  * `spendPkg_access`, `spendPkg_intro`: the package fact `spendPkg GF S` is
    the globals and `ExtraPkgState`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open github_com.decred.dcrd.dcrec

namespace TxscriptInit

/-- The pure facts the spend path's contract structures need of the package state: the two
tweak errors are at different pointers, and the addresses of wire's `littleEndian` and of
`binary.LittleEndian` are not null. -/
def SpendPathPure [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (S : SpendPathState) : Prop :=
  S.tweak ≠ S.infinity ∧ globalAddr wire.v2.littleEndian ≠ null ∧
    globalAddr encoding.binary.LittleEndian ≠ null

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (GF) in
/-- `scriptcrypto.errSchnorrSTooBig` holds, read-only, some error value (its type facts are part
of the statement, since the error type's points-to needs them). -/
noncomputable def ErrSTooBigState : IProp GF :=
  iprop(∃ (_ : secp256k1.v4.schnorr.Error.TypeAssumptions) (ev : secp256k1.v4.schnorr.Error),
    globalAddr scriptcrypto.errSchnorrSTooBig ↦□ ev)

/-- `ErrSTooBigState` is persistent. -/
instance errSTooBigState_persistent : Persistent (ErrSTooBigState GF) := by
  unfold ErrSTooBigState; infer_instance

variable (GF) in
/-- **The package state the spend path reads beside `SpendPathGlobals`**, read-only:
`crypto/fips140`'s `enabled` (`Fips140EnabledInit`), `scriptcrypto.errSchnorrSTooBig`
(`ErrSTooBigState`) and the byte-point table's `sync.Once` (`TxscriptSecp.bytePointsState`). -/
noncomputable def ExtraPkgState : IProp GF :=
  iprop(TxscriptHash.Fips140EnabledInit (GF := GF) ∗ ErrSTooBigState GF ∗
    TxscriptSecp.bytePointsState GF)

variable (GF) in
/-- **The precondition of the composition theorems**: Perennial's `isPkgInit` of `sync`, the
precondition of its `sync.Once` specification. It owns no package variable (module header). -/
noncomputable def ExtraPkgInit : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync)

/-- `ExtraPkgInit` is persistent. -/
instance instPersistentExtraPkgInit : Persistent (ExtraPkgInit GF) := by
  unfold ExtraPkgInit; infer_instance

/-- `ExtraPkgState` is persistent. -/
instance extraPkgState_persistent : Persistent (ExtraPkgState GF) := by
  unfold ExtraPkgState; infer_instance

variable [errors.errorString.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]

/-- The globals give the pure facts `SpendPathPure S`. -/
theorem spendPathPure_of (S : SpendPathState) :
    SpendPathGlobals GF S ⊢ (⌜SpendPathPure S⌝ : IProp GF) := by
  iintro #HG
  ihave %h := SpendPathGlobals.pure (GF := GF) S $$ HG
  unfold SpendPathGlobals
  icases HG with ⟨#Hble, -⟩
  ihave %hnn := typedPointsto_not_null _ _ _ $$ Hble
  ipureintro
  exact ⟨h.1, h.2, hnn⟩

/-- **The globals and `ExtraPkgState` give `scriptPkgs`**: each package fact it brings is built
from its proposition in the two. -/
theorem scriptPkgs_of (S : SpendPathState) :
    SpendPathGlobals GF S ∗ ExtraPkgState GF ⊢ scriptPkgs (GF := GF) := by
  iintro ⟨#HG, #HE⟩
  ihave #HK := SpendPathGlobals.sha256K (GF := GF) S $$ HG
  ihave #HT := SpendPathGlobals.precomputedTags (GF := GF) S $$ HG
  ihave #HR := SpendPathGlobals.ripemd (GF := GF) S $$ HG
  ihave #HO := SpendPathGlobals.opcodeTable (GF := GF) S $$ HG
  ihave #⟨Hgo, HC, HsC, HTw, HsTw⟩ := SpendPathGlobals.secp (GF := GF) S $$ HG
  unfold ExtraPkgState
  icases HE with ⟨#HF, #Herr, #HB⟩
  ihave #Psha : iprop(sha256Pkg (GF := GF)) $$ []
  · iapply pkgFact_intro; iframe HK
  ihave #Pfips : iprop(fips140Pkg (GF := GF)) $$ []
  · iapply pkgFact_intro; iframe HF
  ihave #Pripe : iprop(ripemd160Pkg (GF := GF)) $$ []
  · iapply pkgFact_intro; iframe HR
  ihave #Pch : iprop(chainhashPkg (GF := GF)) $$ []
  · iapply pkgFact_intro; iframe Psha HT
  ihave #Pbp : iprop(bytePointsPkg (GF := GF)) $$ []
  · iapply pkgFact_intro; iframe HB
  ihave #Hsch : iprop(schnorrPkgState (GF := GF)) $$ []
  · unfold schnorrPkgState ErrSTooBigState
    iframe Hgo Herr
    iexists S.tagChallenge
    iframe HC HsC
  ihave #Psch : iprop(schnorrPkg (GF := GF)) $$ []
  · iapply pkgFact_intro; iframe Pch Pbp Hsch
  ihave #Htw : iprop(taprootTweakState (GF := GF)) $$ []
  · unfold taprootTweakState
    iexists S.tagTapTweak
    iframe HTw HsTw
  ihave #Ptw : iprop(taprootTweakPkg (GF := GF)) $$ []
  · iapply pkgFact_intro; iframe Psch Htw
  ihave #Pop : iprop(opcodeTablePkg (GF := GF)) $$ []
  · iapply pkgFact_intro; iframe HO
  iapply pkgFact_intro
  iframe Psha Pfips Pripe Pch Psch Ptw Pop Pbp

variable (GF) in
/-- **The top-level package state as one package fact**: `SpendPathGlobals GF S` and
`ExtraPkgState GF`, registered as a package fact (`Init/PkgFact.lean`) that brings `scriptPkgs`,
so that the node-path triples, whose loops and goroutines pass it to every per-input call,
carry it through `wp_start` and `wp_apply`. -/
noncomputable abbrev spendPkg (S : SpendPathState) : IProp GF :=
  pkgFact go!"btclean/spendpath" iprop(scriptPkgs (GF := GF))
    iprop(SpendPathGlobals GF S ∗ ExtraPkgState GF)

/-- `spendPkg GF S` gives `SpendPathGlobals GF S` and `ExtraPkgState GF`. -/
theorem spendPkg_access (S : SpendPathState) :
    spendPkg GF S ⊢ SpendPathGlobals GF S ∗ ExtraPkgState GF :=
  pkgFact_access _ _ _

/-- `SpendPathGlobals GF S` and `ExtraPkgState GF` give `spendPkg GF S`. -/
theorem spendPkg_intro (S : SpendPathState) :
    SpendPathGlobals GF S ∗ ExtraPkgState GF ⊢ spendPkg GF S := by
  iintro #H
  ihave #Hp := scriptPkgs_of S $$ H
  iapply pkgFact_intro
  iframe Hp H

end

end TxscriptInit
end Perennial
