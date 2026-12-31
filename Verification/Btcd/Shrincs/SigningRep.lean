import Shrincs.KeyMaterial

/-!
  # Ownership of the signing key during prefetch

  The FXMSS cache may keep reading seed material after a stateful signature
  returns. The signer still needs exclusive access to initialize the top
  XMSS layer on the first stateless call. Separate fractions for these
  fields allow either type of signature to come first.

  Checked claims:
  - `signingRep_fields` exposes exactly the fields consumed by the signer.
  - `signingRep_same` recovers the ordinary private-key assertion.
  - `signingRep_share` shares immutable fields and keeps the top layer writable.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Classical in
/-- The top-layer flag and slice have fraction `dt`. The remaining fields have
fraction `dq`, which may be shared with background workers. -/
noncomputable def signingRep (l : Loc) (v : PrivateKey) (dq dt : DFrac) : IProp GF :=
  if dt = dq then iprop(l ↦{dq} v) else
    iprop(structFieldRef PrivateKey go!"skSeed" l ↦{dq} v.skSeed' ∗
      structFieldRef PrivateKey go!"skPRF" l ↦{dq} v.skPRF' ∗
      structFieldRef PrivateKey go!"pub" l ↦{dq} v.pub' ∗
      structFieldRef PrivateKey go!"tree" l ↦{dq} v.tree' ∗
      structFieldRef PrivateKey go!"leaf" l ↦{dq} v.leaf' ∗
      structFieldRef PrivateKey go!"cache" l ↦{dq} v.cache' ∗
      structFieldRef PrivateKey go!"topOnce" l ↦{dt} v.topOnce' ∗
      structFieldRef PrivateKey go!"topLeaves" l ↦{dt} v.topLeaves' ∗ ⌜l ≠ null⌝)

/-- Equal fractions give exactly the usual private-key assertion. -/
theorem signingRep_same (l : Loc) (v : PrivateKey) (dq : DFrac) :
    signingRep (GF := GF) l v dq dq = iprop(l ↦{dq} v) := by
  simp only [signingRep, ↓reduceIte]

/-- A signing key owns each field at the fraction assigned to that field. -/
theorem signingRep_fields (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (l : Loc) (v : PrivateKey) (dq dt : DFrac) :
    signingRep (GF := GF) l v dq dt ⊣⊢
      (structFieldRef PrivateKey go!"skSeed" l ↦{dq} v.skSeed' ∗
        structFieldRef PrivateKey go!"skPRF" l ↦{dq} v.skPRF' ∗
        structFieldRef PrivateKey go!"pub" l ↦{dq} v.pub' ∗
        structFieldRef PrivateKey go!"tree" l ↦{dq} v.tree' ∗
        structFieldRef PrivateKey go!"leaf" l ↦{dq} v.leaf' ∗
        structFieldRef PrivateKey go!"cache" l ↦{dq} v.cache' ∗
        structFieldRef PrivateKey go!"topOnce" l ↦{dt} v.topOnce' ∗
        structFieldRef PrivateKey go!"topLeaves" l ↦{dt} v.topLeaves' ∗ ⌜l ≠ null⌝) := by
  unfold signingRep
  split
  · subst dt; exact privateKey_fields K T C l v dq
  · constructor <;> iintro H <;> iexact H

/-- Making the immutable key fields persistent preserves exclusive access to
the top layer's initialization flag and slice. -/
theorem signingRep_share (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (l : Loc) (v : PrivateKey) :
    (l ↦ v : IProp GF) ⊢ |==> signingRep l v DFrac.discard (DFrac.own 1) := by
  iintro Hsk
  icases (privateKey_fields K T C _ _ _).1 $$ Hsk with
    ⟨Ha, Hb, Hc, Hd, He, Hf, Hg, Hh, %Hn⟩
  ipersist Ha
  ipersist Hb
  ipersist Hc
  ipersist Hd
  ipersist He
  ipersist Hf
  imodintro
  iapply (signingRep_fields K T C _ _ _ _).2
  iframe Ha Hb Hc Hd He Hf
  iframe
  ipureintro; exact Hn

end ShrincsGo
end Perennial
