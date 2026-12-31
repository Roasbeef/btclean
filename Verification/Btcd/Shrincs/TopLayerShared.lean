import Shrincs.SyncInit
import Shrincs.TopLayer
import Shrincs.ParLeaves

/-!
  # Concurrent readers of a parsed key's top layer

  Multiple callers may enter the Go method before the first leaves exist.
  The lock invariant owns the empty slice. Only the winning closure can
  replace it. Every caller can read the published slice after Once.Do.

  Checked claims:
  * `shareTopLayer` transfers a fresh Once and empty slot into the invariant.
  * `wpTopLayerShared` returns the same specified leaves to concurrent readers.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open github_com.btcsuite.btcd.shrincs

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- Every reader sees the leaves published by the winning closure. -/
noncomputable def publishedTop (sk : Loc) (skSeed pkSeed : List UInt8) : IProp GF :=
  iprop(∃ xs : GoSlice, structFieldRef PrivateKey go!"topLeaves" sk ↦□ xs ∗
    xs ↦*□ topLeaves skSeed pkSeed)

/-- The initialization invariant is persistent across competing first calls. -/
noncomputable def sharedTop (sk : Loc) (skSeed pkSeed : List UInt8) : IProp GF :=
  sync.isOnce (structFieldRef PrivateKey go!"topOnce" sk)
    iprop(structFieldRef PrivateKey go!"topLeaves" sk ↦ slice.nil)
    (publishedTop sk skSeed pkSeed)

/-- A newly parsed key has the resources needed to share its top layer. -/
theorem shareTopLayer (sk : Loc) (skSeed pkSeed : List UInt8) :
    (structFieldRef PrivateKey go!"topOnce" sk ↦ (zero_val sync.Once) ∗
      structFieldRef PrivateKey go!"topLeaves" sk ↦ slice.nil : IProp GF) ⊢
    |={⊤}=> □ sharedTop sk skSeed pkSeed := by
  unfold sharedTop publishedTop
  iintro ⟨Ho, Hl⟩
  imod sync.init_Once (structFieldRef PrivateKey go!"topOnce" sk)
    iprop(structFieldRef PrivateKey go!"topLeaves" sk ↦ slice.nil)
    iprop(∃ xs : GoSlice, structFieldRef PrivateKey go!"topLeaves" sk ↦□ xs ∗
      xs ↦*□ topLeaves skSeed pkSeed) ⊤ $$ [Ho Hl] with #H
  · iframe
  imodintro
  imodintro
  iexact H

/-- Concurrent first calls to topLayerLeaves return all 512 specified
WOTS public keys, including when another goroutine initializes the slot. -/
theorem wpTopLayerShared (H : HasherHyps (GF := GF) marshaledSha256)
    (M : Sha256MarshalCode) (HP : SliceToNodePtrContract (GF := GF))
    (MP : MaxProcsContract (GF := GF)) (sk : Loc) (skSeed pkSeed : List UInt8)
    (hsk : skSeed.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        structFieldRef PrivateKey go!"skSeed" sk ↦□ (array.mk 16 (ofU8 skSeed) : node) ∗
        structFieldRef PublicKey go!"pkSeed" (structFieldRef PrivateKey go!"pub" sk)
          ↦□ (array.mk 16 (ofU8 pkSeed) : node) ∗
        □ sharedTop sk skSeed pkSeed : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"topLayerLeaves")) (Val #()))
    {{ (xs : GoSlice), RET #xs;
        structFieldRef PrivateKey go!"topLeaves" sk ↦□ xs ∗ xs ↦*□ topLeaves skSeed pkSeed }} := by
  have K := H.code
  have := K.privateKey_type; have := K.publicKey_type; have := K.node_type
  have := K.hasher_type
  have PL := wpParLeaves H M MP
  unfold sharedTop publishedTop
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, #Hsk, #Hpk, #Ho⟩ HΦ
  ihave #Hinit := syncPkgInit (GF := GF)
  wp_method_call
  wp_call
  wp_auto
  iapply wp_fupd
  ipersist sk
  wp_apply sync.Once.wp_Do $$ [$Ho] as ⟨%xs, #Hl, #Hxs⟩
  · imodintro
    iintro %Ψ0 Hl HΨ0
    iapply wp_fupd
    wp_auto
    let q := structFieldRef PublicKey go!"pkSeed" (structFieldRef PrivateKey go!"pub" sk)
    obtain ⟨k, hk⟩ : ∃ k : Nat, k = 512 := ⟨_, rfl⟩
    let N := fun i => BtcLean.Shrincs.xmssNode skSeed i 0 pkSeed 4 0
    let R := fun _ : Nat => (emp : IProp GF)
    wp_apply PL q pkSeed DFrac.discard (W64 512) k _ R R N (by rw [hk]; rfl) hpk (by omega)
      $$ [] as %xs ⟨-, -, Hxs⟩
    · unfold q R
      iframe Hpk
      isplit
      · iapply BigSepL.bigSepL_emp.2
        itrivial
      imodintro
      iintro %t %x %hx %Ψ Hr _ HΨ
      wp_auto
      wp_apply wpWotsTWPubKey marshaledSha256 H HP t pkSeed _ skSeed DFrac.discard
        (W8 4) (W64 0) _ hsk $$ [Hr] as ⟨Hr, -⟩
      · iframe; iframe Hstart Hend Hsk
      have hx' : (W32 (sint.Z x) : w32).toNat = (sint.Z x).toNat := by
        simp only [W32, BitVec.toNat_ofInt]; omega
      simp only [N, BtcLean.Shrincs.xmssNode, hx']
      iapply HΨ $$ Hr
      iframe
    ipersist Hl
    imod ownSlice_persist $$ Hxs with #Hxs
    imodintro
    iapply HΨ0
    rw [hk]
    unfold topLeaves N
    iexists xs
    iframe #
  imodintro
  iapply HΦ
  iframe #

end Perennial.ShrincsGo
