import Shrincs.Sign

/-!
  # SHRINCS keys: the getters

  `sk.PubKey()` returns a copy of the public key a private key holds and
  `sk.Structure()` its FXMSS structure.

  Checked claims:
  - `wpPubKey`, `wpStructure`: the two getters return the public key, as a
    pointer to a fresh copy, and the structure the private key holds.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `sk.PubKey()` returns a pointer to a fresh copy of the public key `v`
holds, and gives `sk`'s points-to back. -/
theorem wpPubKey (K : ShrincsCode) (sk : Loc) (v : PrivateKey) (dq : DFrac) :
    {{ (sk ↦{dq} v : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"PubKey")) (Val #()))
    {{ (l : Loc), RET #l; l ↦ v.pub' ∗ sk ↦{dq} v }} := by
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type
  wp_start as Hsk
  wp_auto
  icases (privateKey_fields K _ _ _).1 $$ Hsk with ⟨Hsks, Hskp, Hpub, Hst, %Hnn⟩
  wp_auto
  iapply HΦ
  iframe
  iapply (privateKey_fields K _ _ _).2
  iframe
  ipureintro; exact Hnn

/-- `sk.Structure()` returns the structure `v` holds, and gives `sk`'s
points-to back. -/
theorem wpStructure (K : ShrincsCode) (sk : Loc) (v : PrivateKey) (dq : DFrac) :
    {{ (sk ↦{dq} v : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Structure")) (Val #()))
    {{ RET #v.structure'; sk ↦{dq} v }} := by
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type
  wp_start as Hsk
  wp_auto
  icases (privateKey_fields K _ _ _).1 $$ Hsk with ⟨Hsks, Hskp, Hpub, Hst, %Hnn⟩
  wp_auto
  iapply HΦ
  iapply (privateKey_fields K _ _ _).2
  iframe
  ipureintro; exact Hnn

end
end ShrincsGo
end Perennial
