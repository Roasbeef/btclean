import Shrincs.KeyMaterial
import Shrincs.WorkerShares
import Shrincs.WotsKeygen
import Shrincs.SlRoot

/-!
  # The private key's top XMSS layer

  The first call computes the 512 WOTS public keys. Later calls return
  the cached slice at the same fraction as the slice header.
  Each worker borrows its own fraction of the secret
  seed, and the caller recovers all the shares when the workers return.

  Checked claims:
  - `wpTopLayerLeavesSplit` allows the seeds to remain shared during initialization.
  - `wpTopLayerLeaves` uses the same fraction for all four fields.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The two calls to Go's Once.Do used under exclusive ownership of the
Once. A fresh Once runs the supplied closure and marks completion. A
completed Once leaves the receiver unchanged and skips the closure. -/
def OnceContract : Prop :=
  (∀ (p : Loc) (f : GoFunc) (P Q : IProp GF),
    {{ (p ↦ (zeroValDef : sync.Once) ∗ P ∗
        (P -∗ WP (App (Val #f) (Val #())) {{ fun v => iprop(⌜v = #()⌝ ∗ Q) }}) : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType sync.Once.ty @!! go!"Do")) (Val #f))
    {{ (done : sync.Once), RET #(); p ↦ done ∗ ⌜done.done'.v' ≠ W32 0⌝ ∗ Q }}) ∧
  (∀ (p : Loc) (f : GoFunc) (done : sync.Once) (dq : DFrac), done.done'.v' ≠ W32 0 →
    {{ (p ↦{dq} done : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType sync.Once.ty @!! go!"Do")) (Val #f))
    {{ RET #(); p ↦{dq} done }})

/-- An unused cache has a zero Once and a nil slice. A completed cache
owns its share of the top layer derived from the two seeds. -/
noncomputable def topCache (once : sync.Once) (leaves : GoSlice)
    (skSeed pkSeed : List UInt8) (dq : DFrac) : IProp GF :=
  iprop(⌜once = zeroValDef ∧ leaves = slice.nil ∧ dq = DFrac.own 1⌝ ∨
    ⌜once.done'.v' ≠ W32 0⌝ ∗ leaves ↦*{dq} topLeaves skSeed pkSeed)

/-- Reading the top layer borrows the two seeds and returns a completed
cache. A fresh call requires exclusive access to the flag and slice. Later
calls may share both the slice header and the elements. -/
theorem wpTopLayerLeavesSplit (H : HasherHyps (GF := GF) marshaledSha256)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (O : OnceContract (GF := GF)) (sk : Loc) (skSeed pkSeed : List UInt8) (dq dt : DFrac)
    (once : sync.Once) (leaves : GoSlice) (hsk : skSeed.length = 16)
    (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        structFieldRef PrivateKey go!"skSeed" sk ↦{dq} (array.mk 16 (ofU8 skSeed) : node) ∗
        structFieldRef PublicKey go!"pkSeed" (structFieldRef PrivateKey go!"pub" sk)
          ↦{dq} (array.mk 16 (ofU8 pkSeed) : node) ∗
        structFieldRef PrivateKey go!"topOnce" sk ↦{dt} once ∗
        structFieldRef PrivateKey go!"topLeaves" sk ↦{dt} leaves ∗
        topCache once leaves skSeed pkSeed dt : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"topLayerLeaves")) (Val #()))
    {{ (xs : GoSlice) (done : sync.Once), RET #xs;
        structFieldRef PrivateKey go!"skSeed" sk ↦{dq} (array.mk 16 (ofU8 skSeed) : node) ∗
        structFieldRef PublicKey go!"pkSeed" (structFieldRef PrivateKey go!"pub" sk)
          ↦{dq} (array.mk 16 (ofU8 pkSeed) : node) ∗
        structFieldRef PrivateKey go!"topOnce" sk ↦{dt} done ∗
        structFieldRef PrivateKey go!"topLeaves" sk ↦{dt} xs ∗
        ⌜done.done'.v' ≠ W32 0⌝ ∗ xs ↦*{dt} topLeaves skSeed pkSeed }} := by
  have K := H.code
  have := K.privateKey_type; have := K.publicKey_type; have := K.node_type
  have := K.hasher_type
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, Hsk, Hpk, Ho, Hl, Hcache⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  unfold topCache
  icases Hcache with (%hc | ⟨%hd, Hxs⟩)
  swap
  · wp_apply O.2 _ _ once dt hd $$ [Ho] as Ho
    · iframe
    iapply HΦ
    iframe
    ipureintro; exact hd
  obtain ⟨rfl, rfl, hdq⟩ := hc
  rw [hdq]
  let p := structFieldRef PrivateKey go!"skSeed" sk
  let q := structFieldRef PublicKey go!"pkSeed" (structFieldRef PrivateKey go!"pub" sk)
  let l := structFieldRef PrivateKey go!"topLeaves" sk
  let P : IProp GF := iprop(sk_ptr ↦ sk ∗ p ↦{dq} (array.mk 16 (ofU8 skSeed) : node) ∗
    q ↦{dq} (array.mk 16 (ofU8 pkSeed) : node) ∗ l ↦ slice.nil)
  let Q : IProp GF := iprop(sk_ptr ↦ sk ∗ p ↦{dq} (array.mk 16 (ofU8 skSeed) : node) ∗
    q ↦{dq} (array.mk 16 (ofU8 pkSeed) : node) ∗
    ∃ xs, l ↦ xs ∗ xs ↦* topLeaves skSeed pkSeed)
  wp_apply O.1 _ _ P Q $$ [Ho sk Hsk Hpk Hl] as %done ⟨Ho, %hd, HQ⟩
  · unfold P Q p q l
    iframe
    iintro ⟨sk, Hsk, Hpk, Hl⟩
    wp_auto
    let F : DFrac → IProp GF := fun d => iprop(sk_ptr ↦{d} sk)
    let G : DFrac → IProp GF := fun d => iprop(p ↦{d} (array.mk 16 (ofU8 skSeed) : node))
    obtain ⟨k, hk⟩ : ∃ k : Nat, k = 512 := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ := splitWorkers F k (by omega) (DFrac.own 1)
    obtain ⟨b, hb⟩ := splitWorkers G k (by omega) dq
    ihave Hptr := ha.1 $$ sk
    ihave Hseed := hb.1 $$ Hsk
    let R := fun i => iprop(F (a i) ∗ G (b i))
    let N := fun i => BtcLean.Shrincs.xmssNode skSeed i 0 pkSeed 4 0
    have he : iprop([∗list] i ∈ List.range k, R i) ⊣⊢
        iprop(([∗list] i ∈ List.range k, F (a i)) ∗
          ([∗list] i ∈ List.range k, G (b i))) :=
      BigSepL.bigSepL_sep_eqv (Φ := fun _ i => F (a i)) (Ψ := fun _ i => G (b i))
    wp_apply PL q pkSeed dq (W64 512) k _ R R N (by rw [hk]; rfl) hpk (by omega)
      $$ [Hpk Hptr Hseed] as %xs ⟨Hpk, HR, Hxs⟩
    · iframe
      isplitl [Hptr Hseed]
      · iapply he.2; iframe
      imodintro
      iintro %t %x %hx %Ψ Hr ⟨sk, Hsk⟩ HΨ
      unfold F G p
      wp_auto
      wp_apply wpWotsTWPubKey marshaledSha256 H HP t pkSeed _ skSeed _
        (W8 4) (W64 0) _ hsk $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe; iframe Hstart Hend
      have hx' : (W32 (sint.Z x) : w32).toNat = (sint.Z x).toNat := by
        simp only [W32, BitVec.toNat_ofInt]; omega
      simp only [N, BtcLean.Shrincs.xmssNode, hx']
      iapply HΨ $$ Hr
      unfold R F G p
      iframe
    icases he.1 $$ HR with ⟨Hptr, Hseed⟩
    ihave sk := ha.2 $$ Hptr
    ihave Hsk := hb.2 $$ Hseed
    unfold F G p
    wp_auto
    rw [hk]
    unfold topLeaves N
    iframe
    ipureintro; rfl
  unfold Q p q l
  icases HQ with ⟨sk, Hsk, Hpk, %xs, Hl, Hxs⟩
  wp_auto
  iapply HΦ
  iframe
  ipureintro; exact hd

/-- Reading the top layer borrows the two seeds and returns a completed
cache, whether it has to calculate the leaves or already owns them. -/
theorem wpTopLayerLeaves (H : HasherHyps (GF := GF) marshaledSha256)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (O : OnceContract (GF := GF)) (sk : Loc) (skSeed pkSeed : List UInt8) (dq : DFrac)
    (once : sync.Once) (leaves : GoSlice) (hsk : skSeed.length = 16)
    (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        structFieldRef PrivateKey go!"skSeed" sk ↦{dq} (array.mk 16 (ofU8 skSeed) : node) ∗
        structFieldRef PublicKey go!"pkSeed" (structFieldRef PrivateKey go!"pub" sk)
          ↦{dq} (array.mk 16 (ofU8 pkSeed) : node) ∗
        structFieldRef PrivateKey go!"topOnce" sk ↦{dq} once ∗
        structFieldRef PrivateKey go!"topLeaves" sk ↦{dq} leaves ∗
        topCache once leaves skSeed pkSeed dq : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"topLayerLeaves")) (Val #()))
    {{ (xs : GoSlice) (done : sync.Once), RET #xs;
        structFieldRef PrivateKey go!"skSeed" sk ↦{dq} (array.mk 16 (ofU8 skSeed) : node) ∗
        structFieldRef PublicKey go!"pkSeed" (structFieldRef PrivateKey go!"pub" sk)
          ↦{dq} (array.mk 16 (ofU8 pkSeed) : node) ∗
        structFieldRef PrivateKey go!"topOnce" sk ↦{dq} done ∗
        structFieldRef PrivateKey go!"topLeaves" sk ↦{dq} xs ∗
        ⌜done.done'.v' ≠ W32 0⌝ ∗ xs ↦*{dq} topLeaves skSeed pkSeed }} := by
  exact wpTopLayerLeavesSplit H HP PL O sk skSeed pkSeed dq dq once leaves hsk hpk

end ShrincsGo
end Perennial
