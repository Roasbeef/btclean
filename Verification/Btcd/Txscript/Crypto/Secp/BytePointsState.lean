import Txscript.Crypto.Secp.Table
import Perennial.Proof.sync.Once__Do

/-!
  # The package state of the byte-point table

  `s256BytePoints` computes the table of `scalarBaseMultNonConstFast` once,
  under the `sync.Once` `s256BytePointsOnce`. `BytePointsOnce` is the
  package state that needs (`BaseMult.lean` proves the table from it), and
  `bytePointsState` states it with the code assumptions it mentions bound
  inside, so that the package fact `bytePointsPkg` (`Init/ScriptPkgs.lean`)
  can be stated where those code assumptions are not in scope. They are
  propositions, so the bound copies are the ambient ones.

  Checked claims:
  * `BytePointsReady`, `BytePointsOnce` and `bytePointsState` are
    persistent.
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

section once
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [sync.Assumptions]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
variable [secp256k1.v4.bytePointTable.TypeAssumptions]

variable (GF) in
/-- The precondition of the one run of `loadBytePoints`: ownership of the
package variable `s256BytePointsData`, at any value. -/
noncomputable def BytePointsUnset : IProp GF :=
  iprop(∃ v : Loc, globalAddr secp256k1.v4.s256BytePointsData ↦ v)

variable (GF) in
/-- What every call of `s256BytePointsOnce.Do(loadBytePoints)` returns:
`s256BytePointsData` holds, read-only, a pointer to a read-only table in
`TableRep`. -/
noncomputable def BytePointsReady : IProp GF :=
  iprop(∃ (t : Loc) (T : List (GoArray secp256k1.v4.JacobianPoint 256)),
    globalAddr secp256k1.v4.s256BytePointsData ↦□ t ∗
    t ↦□ (array.mk 32 T : secp256k1.v4.bytePointTable) ∗ ⌜TableRep T⌝)

/-- The table, once computed, is persistent. -/
instance instPersistentBytePointsReady : Persistent (BytePointsReady GF) := by
  unfold BytePointsReady; infer_instance

variable (GF) in
/-- The package state `s256BytePoints` needs: Perennial's `isPkgInit` of
`sync` (the precondition of its `Once.Do` specification), and the invariant of
`s256BytePointsOnce`: `loadBytePoints` runs once, from `BytePointsUnset`, and
every `Do` returns `BytePointsReady`. -/
noncomputable def BytePointsOnce : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync ∗
    sync.isOnce (globalAddr secp256k1.v4.s256BytePointsOnce) (BytePointsUnset GF)
      (BytePointsReady GF))

/-- `BytePointsOnce` is persistent. -/
instance instPersistentBytePointsOnce : Persistent (BytePointsOnce GF) := by
  unfold BytePointsOnce; infer_instance

end once

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (GF) in
/-- **The byte-point table's package state, with its code assumptions bound**: for the code
assumptions `BytePointsOnce` mentions (Perennial's `sync.Assumptions` and the type facts of
the four secp256k1/v4 types and of `bytePointTable`), `BytePointsOnce` holds. -/
noncomputable def bytePointsState : IProp GF :=
  iprop(∃ (_ : sync.Assumptions) (_ : secp256k1.v4.FieldVal.TypeAssumptions)
    (_ : secp256k1.v4.ModNScalar.TypeAssumptions) (_ : secp256k1.v4.JacobianPoint.TypeAssumptions)
    (_ : secp256k1.v4.PublicKey.TypeAssumptions) (_ : secp256k1.v4.bytePointTable.TypeAssumptions),
    BytePointsOnce GF)

/-- `bytePointsState` is persistent. -/
instance instPersistentBytePointsState : Persistent (bytePointsState GF) := by
  unfold bytePointsState; infer_instance

/-- With the code assumptions in scope, `BytePointsOnce` gives `bytePointsState`. -/
theorem bytePointsState_intro [sync.Assumptions] [secp256k1.v4.FieldVal.TypeAssumptions]
    [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
    [secp256k1.v4.PublicKey.TypeAssumptions] [secp256k1.v4.bytePointTable.TypeAssumptions] :
    BytePointsOnce GF ⊢ bytePointsState GF := by
  iintro #H
  unfold bytePointsState
  iexists ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›
  iexact H

/-- With the code assumptions in scope, `bytePointsState` gives `BytePointsOnce`. -/
theorem bytePointsState_elim [sync.Assumptions] [secp256k1.v4.FieldVal.TypeAssumptions]
    [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
    [secp256k1.v4.PublicKey.TypeAssumptions] [secp256k1.v4.bytePointTable.TypeAssumptions] :
    bytePointsState GF ⊢ BytePointsOnce GF := by
  iintro #H
  unfold bytePointsState
  icases H with ⟨%_, %_, %_, %_, %_, %_, #H⟩
  iexact H

end

end TxscriptSecp
end Perennial
