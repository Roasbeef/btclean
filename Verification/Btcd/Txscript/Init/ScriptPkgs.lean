import Txscript.Init.PkgFact
import Txscript.Crypto.Hash.Sha256Block
import Txscript.Crypto.Hash.Ripemd160Base
import Txscript.Crypto.Hash.Fips140
import Txscript.Crypto.Secp.SchnorrArith
import Txscript.Crypto.Spec
import Txscript.Crypto.Bytes
import Txscript.Tokenizer.State
import Txscript.Crypto.Secp.BytePointsState

/-!
  # The package state the script check reads, as package facts

  Each fact below is a statement about package variables after their
  initialisers have run, registered as a package fact (`PkgFact.lean`) so
  that it is a precondition of the triples that read it. None depends on a
  value the initialisers allocate, so each is a closed proposition, not a
  closed entailment.

  * `sha256Pkg`: `_K` of `crypto/internal/fips140/sha256` (`sha256K`), read
    by `crypto/sha256.Sum256` and the digest.
  * `fips140Pkg` (defined in `Crypto/Hash/Fips140.lean`): `enabled` of
    `crypto/fips140` (`Fips140EnabledInit`), read by `crypto/sha1.Sum`.
  * `ripemd160Pkg`: the four tables of `x/crypto/ripemd160`
    (`ripemdTables`), read by `scriptcrypto.Ripemd160`.
  * `chainhashPkg`: chainhash's `precomputedTags` (`precomputedTagsSha256`),
    read by `chainhash.TaggedHash`.
  * `schnorrPkg`: `scriptcrypto.groupOrder`, `errSchnorrSTooBig` and
    chainhash's `TagBIP0340Challenge`, read by the Schnorr leaves.
  * `taprootTweakPkg`: chainhash's `TagTapTweak`, read by the Taproot
    output-key leaves.
  * `opcodeTablePkg`: txscript's `opcodeArray` and `opcodeArrayRef`
    (`isOpcodeTable`), read by the tokenizer of `calcSignatureHash`.
  * `bytePointsPkg`: secp256k1/v4's `s256BytePointsOnce` and
    `s256BytePointsData` (`TxscriptSecp.bytePointsState`), read by
    `ScalarBaseMultNonConst` in the ECDSA and Schnorr verifiers and the
    Taproot tweak.

  The dependencies follow the callers: `chainhashPkg` brings `sha256Pkg`
  (`TaggedHash` calls SHA-256), `schnorrPkg` brings `chainhashPkg` and
  `bytePointsPkg`, and `taprootTweakPkg` brings `schnorrPkg`. `scriptPkgs` brings all eight and
  states nothing itself: it is the one fact the triples above the
  cryptographic leaves take, from which `wp_apply` proves each leaf's fact.

  `chainhashPkg`'s proposition, `precomputedTagsSha256`, is defined here so
  that the contract of `chainhash.TaggedHash` (`Crypto/Contracts.lean`) can
  name it.

  Checked claims:
  * `precomputedTagsSha256` is persistent (`instPersistentPrecomputedTagsSha256`).
  * `schnorrPkgState` and `taprootTweakState` are persistent.
  * `scriptPkgs_opcodeTable`: `scriptPkgs` gives the opcode table.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open github_com.decred.dcrd.dcrec

namespace TxscriptHash
namespace S256Go

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- **The tag cache holds SHA-256 hashes.** The package variable `chainhash.precomputedTags`
holds, read-only, a map each of whose entries is the SHA-256 of its key. -/
noncomputable def precomputedTagsSha256 : IProp GF :=
  iprop(∃ (mref : Loc) (m : GMap GoString chainhash.v2.Hash),
    globalAddr chainhash.v2.precomputedTags ↦□ mref ∗ mref ↦$□ m ∗
    ⌜∀ k h, m !! k = some h → h = array.mk 32 (S256.sha256 k)⌝)

/-- `precomputedTagsSha256` is persistent. -/
instance instPersistentPrecomputedTagsSha256 : Persistent (precomputedTagsSha256 (GF := GF)) := by
  unfold precomputedTagsSha256; infer_instance

end
end S256Go
end TxscriptHash

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The Schnorr leaves' package state: `scriptcrypto.groupOrder` holds the bytes of `n`,
`scriptcrypto.errSchnorrSTooBig` holds some error value (its type facts are part of the
statement, since the error type's points-to needs them), and `chainhash.TagBIP0340Challenge`
holds a slice of the tag's bytes, all read-only. -/
noncomputable def schnorrPkgState : IProp GF :=
  iprop(globalAddr scriptcrypto.groupOrder ↦□
      (array.mk 32 (TxscriptCrypto.ofU8 _root_.BtcLean.Btcd.ScriptCrypto.groupOrderBytes) :
        GoArray w8 32) ∗
    (∃ (_ : secp256k1.v4.schnorr.Error.TypeAssumptions) (ev : secp256k1.v4.schnorr.Error),
      globalAddr scriptcrypto.errSchnorrSTooBig ↦□ ev) ∗
    (∃ stag : GoSlice, globalAddr chainhash.v2.TagBIP0340Challenge ↦□ stag ∗
      stag ↦*□ TxscriptCrypto.ofU8 "BIP0340/challenge".toUTF8.toList))

/-- `schnorrPkgState` is persistent. -/
instance instPersistentSchnorrPkgState : Persistent (schnorrPkgState (GF := GF)) := by
  unfold schnorrPkgState; infer_instance

/-- The Taproot output-key leaves' package state: `chainhash.TagTapTweak` holds a slice of the
tag's bytes, read-only. -/
noncomputable def taprootTweakState : IProp GF :=
  iprop(∃ stag : GoSlice, globalAddr chainhash.v2.TagTapTweak ↦□ stag ∗
    stag ↦*□ TxscriptCrypto.ofU8 _root_.BtcLean.Btcd.ScriptCrypto.tapTweakTag)

/-- `taprootTweakState` is persistent. -/
instance instPersistentTaprootTweakState : Persistent (taprootTweakState (GF := GF)) := by
  unfold taprootTweakState; infer_instance

/-- **`_K` holds the SHA-256 round constants**, as a package fact. -/
noncomputable abbrev sha256Pkg : IProp GF :=
  pkgFact go!"btclean/crypto/sha256" iprop(True) (TxscriptHash.S256Go.sha256K (GF := GF))

/-- **The RIPEMD-160 tables hold their initialisers' values**, as a package fact. -/
noncomputable abbrev ripemd160Pkg : IProp GF :=
  pkgFact go!"btclean/x/crypto/ripemd160" iprop(True) (TxscriptHash.RipeGo.ripemdTables (GF := GF))

/-- **Chainhash's tag cache holds SHA-256 hashes**, as a package fact that brings
`sha256Pkg`. -/
noncomputable abbrev chainhashPkg : IProp GF :=
  pkgFact go!"btclean/chainhash" iprop(sha256Pkg (GF := GF) ∗ True)
    (TxscriptHash.S256Go.precomputedTagsSha256 (GF := GF))

/-- **The byte-point table's package state** (`TxscriptSecp.bytePointsState`), as a package
fact. -/
noncomputable abbrev bytePointsPkg : IProp GF :=
  pkgFact go!"btclean/secp256k1/bytePoints" iprop(True) (TxscriptSecp.bytePointsState GF)

/-- **The Schnorr leaves' package state** (`schnorrPkgState`), as a package fact that brings
`chainhashPkg` and `bytePointsPkg`. -/
noncomputable abbrev schnorrPkg : IProp GF :=
  pkgFact go!"btclean/scriptcrypto/schnorr"
    iprop(chainhashPkg (GF := GF) ∗ bytePointsPkg (GF := GF) ∗ True) (schnorrPkgState (GF := GF))

/-- **The Taproot output-key leaves' package state** (`taprootTweakState`), as a package fact
that brings `schnorrPkg`. -/
noncomputable abbrev taprootTweakPkg : IProp GF :=
  pkgFact go!"btclean/scriptcrypto/taproot" iprop(schnorrPkg (GF := GF) ∗ True)
    (taprootTweakState (GF := GF))

/-- **The opcode table at the address of `opcodeArray`**, as a package fact. -/
noncomputable abbrev opcodeTablePkg : IProp GF :=
  pkgFact go!"btclean/txscript/opcodeArray" iprop(True)
    (TxscriptTokenizer.isOpcodeTable (GF := GF) (globalAddr txscript.v2.opcodeArray))

/-- **The package state the script check reads that does not depend on an allocated value**: a
package fact that brings the eight facts above and states nothing else. -/
noncomputable abbrev scriptPkgs : IProp GF :=
  pkgFact go!"btclean/script" iprop(sha256Pkg (GF := GF) ∗ fips140Pkg (GF := GF) ∗
    ripemd160Pkg (GF := GF) ∗ chainhashPkg (GF := GF) ∗ schnorrPkg (GF := GF) ∗
    taprootTweakPkg (GF := GF) ∗ opcodeTablePkg (GF := GF) ∗ bytePointsPkg (GF := GF) ∗ True)
    iprop(True)

/-- `scriptPkgs` gives the opcode table at the address of `opcodeArray`. -/
theorem scriptPkgs_opcodeTable :
    scriptPkgs (GF := GF) ⊢
      TxscriptTokenizer.isOpcodeTable (globalAddr txscript.v2.opcodeArray) := by
  iintro #H
  ihave ⟨-, -, -, -, -, -, #Ho, -⟩ := pkgFact_deps _ _ _ $$ H
  iapply pkgFact_access _ _ _ $$ Ho

end

end Perennial
