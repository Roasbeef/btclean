import Txscript.Init.LittleEndian
import Txscript.Init.SigDeps
import Txscript.Init.SigDepsResidual
import Txscript.Init.SpendPath
import Txscript.Init.OpcodeInit
import Txscript.Init.SpendPathPkgs
import Txscript.Init.SecpInit
import Txscript.Init.ClosedOwnership
import Lean

/-!
  # Axiom audit for the package-state facts

  Checks the transitive axiom dependencies of the theorems below against the
  repository's allowlist: `propext`, `Classical.choice`, `Quot.sound`, plus
  the natively checked `bv_decide` certificates of the codec proofs
  (`AGENTS.md`). The `FuncUnfold` and `TypeAssumptions` instances and the
  remaining contracts are parameters, never axioms.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.TxscriptInit.littleEndian_global,
      ``Perennial.TxscriptInit.littleEndianUint16Spec_of_ne_null,
      ``Perennial.TxscriptInit.littleEndianUint32Spec_of_ne_null,
      ``Perennial.TxscriptEngine.Sig.SigDeps.littleEndian_global,
      ``Perennial.TxscriptEngine.Sig.SigDeps.littleEndianUint16Spec,
      ``Perennial.TxscriptEngine.Sig.SigDeps.littleEndianUint32Spec,
      ``Perennial.TxscriptEngine.Sig.errorString_ne_nil,
      ``Perennial.TxscriptEngine.Sig.SigDepsResidual.deps,
      ``Perennial.TxscriptEngine.Sig.SigDepsResidual.deps_ecdsaErr,
      ``Perennial.TxscriptEngine.Sig.SigDepsResidual.deps_le,
      ``Perennial.TxscriptEngine.Sig.SigDepsResidual.deps_errIdx,
      ``Perennial.TxscriptInit.wpErrorsNew,
      ``Perennial.TxscriptInit.errorString_ne,
      ``Perennial.TxscriptInit.wpScriptcryptoVarsInit,
      ``Perennial.TxscriptInit.wpTxscriptVarsInit,
      ``Perennial.TxscriptInit.wpTxscriptSuccessInit,
      ``Perennial.TxscriptInit.wpWireAlloc,
      ``Perennial.TxscriptInit.wpChainhashAlloc,
      ``Perennial.TxscriptInit.wpScriptcryptoAlloc,
      ``Perennial.TxscriptInit.wpRipemdAlloc,
      ``Perennial.TxscriptInit.wpRipemdVarsInit,
      ``Perennial.TxscriptInit.SpendPathGlobals.ripemd,
      ``Perennial.TxscriptInit.SpendPathGlobals.sha256K,
      ``Perennial.TxscriptInit.SpendPathGlobals.precomputedTags,
      ``Perennial.TxscriptInit.wpSha256Alloc,
      ``Perennial.TxscriptInit.wpSha256VarsInit,
      ``Perennial.TxscriptInit.tagCache_insert,
      ``Perennial.TxscriptInit.wpChainhashVarsInit,
      ``Perennial.TxscriptInit.wpSecpAlloc,
      ``Perennial.TxscriptInit.wpSchnorrAlloc,
      ``Perennial.TxscriptInit.wpSchnorrVarsInit,
      ``Perennial.TxscriptInit.wpTxscriptAlloc,
      ``Perennial.TxscriptInit.tag_bytes,
      ``Perennial.TxscriptInit.tag_bytes_secp,
      ``Perennial.TxscriptInit.SpendPathGlobals.secp,
      ``Perennial.TxscriptInit.wpSpendPathInit,
      ``Perennial.TxscriptInit.SpendPathGlobals.sig,
      ``Perennial.TxscriptInit.SpendPathGlobals.tap,
      ``Perennial.TxscriptInit.SpendPathGlobals.pure,
      ``Perennial.TxscriptInit.SpendPathGlobals.opcodeTable,
      ``Perennial.TxscriptInit.SpendPathGlobals.witness,
      ``Perennial.TxscriptInit.wpEntryStmt,
      ``Perennial.TxscriptInit.wpEntryStmts,
      ``Perennial.TxscriptInit.spendPathOpcodeInit_impl,
      ``Perennial.TxscriptInit.opcodeEntries_fields,
      ``Perennial.TxscriptInit.opcodeEntries_table,
      ``Perennial.TxscriptInit.wpTxscriptOpcodeInit,
      ``Perennial.pkgFact_persistent,
      ``Perennial.pkgFact_access,
      ``Perennial.pkgFact_deps,
      ``Perennial.pkgFact_intro,
      ``Perennial.scriptPkgs_opcodeTable,
      ``Perennial.TxscriptInit.spendPathPure_of,
      ``Perennial.TxscriptInit.scriptPkgs_of,
      ``Perennial.TxscriptInit.spendPkg_access,
      ``Perennial.TxscriptInit.spendPkg_intro,
      ``Perennial.TxscriptInit.extraPkgState_freeList,
      ``Perennial.TxscriptInit.iOwn_closed_false,
      ``Perennial.TxscriptInit.iface_typed_heap,
      ``Perennial.TxscriptInit.spendPathGlobals_closed_false] do
    let axioms ← liftCoreM (collectAxioms name)
    -- The repository's codec laws carry `bv_decide` certificates; they reach
    -- the `SigDeps` corollaries through the `Codec` instances `SigDeps`
    -- mentions and are on the repository allowlist.
    let extra := axioms.filter fun ax =>
      !allowed.contains ax && !(ax.toString.splitOn "_native.bv_decide.ax").length > 1
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
