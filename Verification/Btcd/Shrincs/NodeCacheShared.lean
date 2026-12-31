import Shrincs.NodeCacheAuthPath
import Shrincs.SyncInit
import Shrincs.ParLeaves
import Perennial.Proof.sync.Link

/-!
  # Concurrent authentication with one node cache

  The mutex protects both maps, including the active and prefetched rows of
  a balanced subtree. Callers share the immutable key and keep their own
  output buffers. The deferred unlock returns the updated rows to the mutex.

  Checked claims:
  - `shareNodeCache` turns exclusive ownership into a persistent cache.
  - `wpNodeCacheAuthPathShared` appends the specified siblings for any
    caller with a shared cache and its own signature buffer.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open github_com.btcsuite.btcd.shrincs

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- The mutex grants each caller exclusive access to the cache payload. -/
noncomputable def sharedCache (st : Structure) (sk pkSeed : List UInt8) (c : Loc) : IProp GF :=
  sync.isMutex (structFieldRef nodeCache go!"mu" c) (cachePayload st sk pkSeed c)

/-- A newly built cache can be shared among readers of its key. -/
theorem shareNodeCache (K : ShrincsCode) (CC : CacheCode) (st : Structure)
    (sk pkSeed : List UInt8) (c : Loc) :
    ownCache (GF := GF) st sk pkSeed c ⊢ |={⊤}=> □ sharedCache st sk pkSeed c := by
  unfold sharedCache
  iintro Hc
  icases (ownCache_split K CC st sk pkSeed c).1 $$ Hc with ⟨Hm, Hbody⟩
  imod sync.init_Mutex (cachePayload st sk pkSeed c) ⊤ _ $$ Hm [Hbody] with #H
  · iframe
  imodintro
  imodintro
  iexact H

/-- Callers using the same cache append the specified siblings while sharing
the immutable key, even if another caller has the mutex on entry. -/
theorem wpNodeCacheAuthPathShared
    (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (MP : MaxProcsContract (GF := GF))
    (T : TreeCode) (CC : CacheCode) (c : Loc) (pkSeed : List UInt8) (sig : GoSlice)
    (bs : List UInt8) (pk ls : Loc) (sk : List UInt8) (tp : Loc) (st : Structure)
    (leaf : Leaf) (hv : validStructure st) (hsk : sk.length = 16) (hpk : pkSeed.length = 16)
    (hin : FxmssNodeInRange st leaf.index'.toNat (255 - leaf.depth'.toNat))
    (hbal : st.Shape' = W8 1 → leaf.depth' = st.Depth') :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        sig ↦* ofU8 bs ∗ ownSliceCap w8 sig (DFrac.own 1) ∗
        pk ↦□ (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦□ leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        tp ↦□ prescribedTree st ∗ □ sharedCache st sk pkSeed c : IProp GF) }}
      (App (App (App (App (App
        (Val (c @!! go.GoType.PointerType nodeCache.ty @!! go!"authPath"))
        (Val #sig)) (Val #pk)) (Val #ls)) (Val #tp)) (Val #leaf))
    {{ (out : GoSlice), RET #out; □ sharedCache st sk pkSeed c ∗
        out ↦* ofU8 (bs ++ BtcLean.Shrincs.concat ((List.range leaf.depth'.toNat).map fun l =>
          BtcLean.Shrincs.fxmssNode sk ((leaf.index'.toNat >>> l) ^^^ 1)
            (255 - leaf.depth'.toNat + l) pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat)) ∗
        ownSliceCap w8 out (DFrac.own 1) }} := by
  let m := structFieldRef nodeCache go!"mu" c
  let R := cachePayload (GF := GF) st sk pkSeed c
  refine wpNodeCacheAuthPathWithLock H M HP (wpParLeaves H M MP) T CC c pkSeed sig bs pk ls sk
    tp st leaf hv hsk hpk hin hbal iprop(□ sharedCache st sk pkSeed c)
    iprop(isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.isMutex m R ∗ sync.ownMutex m) ?_ ?_
  · unfold sharedCache
    iintro %Φ #Hcache HΦ
    ihave #Hinit := syncPkgInit (GF := GF)
    wp_apply sync.Mutex.wp_Lock m R $$ [] as ⟨Hmu, Hpayload⟩
    · iframe Hcache
    iapply HΦ
    iframe
    iframe #
  · unfold sharedCache
    iintro %Φ ⟨⟨#Hinit, #Hcache, Hmu⟩, Hpayload⟩ HΦ
    wp_apply sync.Mutex.wp_Unlock m R $$ [Hmu Hpayload]
    · iframe; iframe Hcache
    iapply HΦ
    imodintro
    iexact Hcache

end Perennial.ShrincsGo
