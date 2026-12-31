import Shrincs.VerifyGuard
import Shrincs.GenerateKeyCached
import Shrincs.CacheCode
import Shrincs.SignVerify

/-!
  # Semantics guard for signing and generation

  Check the exact public calls under the same extended model as the verifier.
  Code assumptions, including the synchronization library, transfer from the
  base model. RecordApproved, processor count and the three conversions
  that the model does not supply stay explicit.

  Checked claims:
  * The tree, key, cache, synchronization and cloning code assumptions
    hold after extending the model.
  * The public triples require the stated inputs and package resources.
-/

namespace Perennial.ShrincsGo.SemanticsModel
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs
open TxscriptCrypto TxscriptHash.S256Go

section code
variable [GooseExts] [GoGlobalContext] [L : GoLocalContext] [sem : go.Semantics]

/-- The extended model preserves the translated definitions in `TreeCode`. -/
theorem treeCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (K : TreeCode) : @TreeCode _ _ (extend L conv)
      (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, K

/-- The extended model preserves the translated definitions in `KeyCode`. -/
theorem keyCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (K : KeyCode) : @KeyCode _ _ (extend L conv)
      (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, K

/-- The extended model preserves the translated definitions in `GenerateCode`. -/
theorem generateCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (K : GenerateCode) : @GenerateCode _ _ (extend L conv)
      (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, K

/-- The extended model preserves the translated definitions in `CacheCode`. -/
theorem cacheCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (K : CacheCode) : @CacheCode _ _ (extend L conv)
      (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, K

/-- The extended model preserves the translated definitions in `sync.Assumptions`. -/
theorem syncCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (K : sync.Assumptions) : @sync.Assumptions _ _ (extend L conv)
      (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, K

/-- Cloning a node slice calls the same Go definition in the extended model. -/
theorem cloneCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (K : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty)) :
    @FuncUnfold _ (semanticsExtend conv hU).sem_fn _ slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty) := by
  shrincs_transport L, conv, hU, K

end code

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

-- The runtime supplies a positive processor count bounded by the WaitGroup representation.
example : MaxProcsContract (GF := GF) =
    ({{ (True : IProp GF) }}
      (App (Val (@! runtime.GOMAXPROCS)) (Val #(W64 0)))
     {{ (n : w64), RET #n; ⌜0 < sint.Z n ∧ sint.Z n < 2 ^ 31⌝ }}) := rfl

set_option maxHeartbeats 400000 in
-- The full key and top-layer postcondition elaborates under the extended heap.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : Sha256Code) (E : GenericSha256Executed) (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (S : sync.Assumptions)
    (hR : @RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (hp : @SliceToNodePtrContract _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice))
    (mp : @MaxProcsContract _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (G : GenerateCode) (CL : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty)) : True := by
  obtain ⟨-, K', KS', E', M', -, -, -⟩ := semanticsHypotheses_consistent hU K KS E M
  have G' := generateCode_extend nodeOfSlice hU G
  have CL' := cloneCode_extend nodeOfSlice hU CL
  have T' := treeCode_extend nodeOfSlice hU T
  have C' := keyCode_extend nodeOfSlice hU C
  have S' := syncCode_extend nodeOfSlice hU S
  let semExt := semanticsExtend nodeOfSlice hU
  let hExt : HeapGS hlc GF := extendHeapGS hG nodeOfSlice
  let _ : go.Semantics := semExt
  have := fun (seed : GoSlice) (sd : List UInt8)
      (dq : DFrac) (st : Structure) (hv : validStructure st)
      (eSeed : GoInterface) =>
    (@wpGenerateKey_of _ _ _ _ hlc GF hExt semExt S' K' KS' E' hR M'
      T' C' G' hp mp CL' seed sd dq st hv eSeed :
      {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ seed ↦*{dq} ofU8 sd ∗
          globalAddr ErrInvalidSeedSize ↦□ eSeed : IProp GF) }}
        (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
          (Val #slice.nil))
      {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
          if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
          match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
          | .error _ => False
          | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗
              ∃ (once : sync.Once) (leaves : GoSlice), ⌜once.done'.v' ≠ W32 0⌝ ∗
                l ↦ privateKeyOf seckey pubkey st once leaves ∗
                topCache once leaves (BtcLean.Shrincs.slice sd 0 16)
                  (BtcLean.Shrincs.slice sd 32 48)
                  (DFrac.own 1) }})
  trivial

set_option maxHeartbeats 400000 in
-- The signer carries the options, key fractions and error globals across the extension.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : Sha256Code) (E : GenericSha256Executed) (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (S : sync.Assumptions)
    (hR : @RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (hp : @SliceToNodePtrContract _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice))
    (mp : @MaxProcsContract _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (H : HmacCode) (P : PrfMsgCode) (hoff : TxscriptHash.GodebugFips140NotOnly) : True := by
  obtain ⟨-, K', KS', E', M', HS, -, HE, H', P'⟩ :=
    signHypotheses_consistent hU K KS E M H P
  have T' := treeCode_extend nodeOfSlice hU T
  have C' := keyCode_extend nodeOfSlice hU C
  have S' := syncCode_extend nodeOfSlice hU S
  let semExt := semanticsExtend nodeOfSlice hU
  let hExt : HeapGS hlc GF := extendHeapGS hG nodeOfSlice
  let _ : go.Semantics := semExt
  have := fun (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
      (sd : List UInt8) (hsd : sd.length = 48) (st : Structure) (seckey pubkey : List UInt8)
      (hk : BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) = .ok (seckey, pubkey))
      (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
      (once : sync.Once) (leaves : GoSlice) (eCtx eG eSf eSl : GoInterface)
      (heG : eG ≠ interface.nil) =>
    (@wpSign_of _ _ _ _ hlc GF hExt semExt S' K' KS' E' hR M'
      HS hp mp T' C' HE P' H' hoff msg ctx m c dq hdq sk
      sd hsd st seckey pubkey hk opts ps dop once leaves eCtx eG eSf eSl heG :
      {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
          msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
          sk ↦{dq} privateKeyOf seckey pubkey st once leaves ∗
          topCache once leaves (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 32 48) dq ∗
          opts ↦*{dop} ps.map Prod.fst ∗ ([∗list] p ∈ ps, signOptionFn p.1 p.2) ∗
          globalAddr disabledRoot ↦□ (array.mk 16 (ofU8 disabledBytes) : node) ∗
          globalAddr ErrStatefulDisabled ↦□ eSf ∗ globalAddr ErrStatelessDisabled ↦□ eSl ∗
          globalAddr ErrContextTooLong ↦□ eCtx ∗
          globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
        (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Sign"))
          (Val #msg)) (Val #ctx)) (Val #opts))
      {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
          msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
          opts ↦*{dop} ps.map Prod.fst ∗
          (∃ done xs, sk ↦{dq} privateKeyOf seckey pubkey st done xs ∗
            topCache done xs (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 32 48) dq) ∗
          signResult st m c seckey (BtcLean.Shrincs.slice pubkey 16 32)
            (BtcLean.Shrincs.slice pubkey 32 48) (applyOpts (ps.map Prod.snd))
            s' e eCtx eG eSf eSl }})
  trivial

set_option maxHeartbeats 400000 in
-- The nested calls check all four postconditions in the extended model.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : Sha256Code) (E : GenericSha256Executed) (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (S : sync.Assumptions)
    (hR : @RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (hp : @SliceToNodePtrContract _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice))
    (mp : @MaxProcsContract _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (G : GenerateCode) (CL : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (H : HmacCode) (P : PrfMsgCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (ha : @SliceToBytesContract _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU) 560)
    (hb : @SliceToBytesContract _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU) 512) : True := by
  obtain ⟨-, K', KS', E', M', HS, HC, HE, H', P'⟩ :=
    signHypotheses_consistent hU K KS E M H P
  have G' := generateCode_extend nodeOfSlice hU G
  have CL' := cloneCode_extend nodeOfSlice hU CL
  have T' := treeCode_extend nodeOfSlice hU T
  have C' := keyCode_extend nodeOfSlice hU C
  have S' := syncCode_extend nodeOfSlice hU S
  let semExt := semanticsExtend nodeOfSlice hU
  let hExt : HeapGS hlc GF := extendHeapGS hG nodeOfSlice
  let _ : go.Semantics := semExt
  have := fun (seed : GoSlice) (sd : List UInt8)
      (hsd : sd.length = 48) (dsd : DFrac) (st : Structure)
      (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32))
      (msg ctx : GoSlice) (m c : List UInt8) (hc : c.length ≤ 255)
      (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
      (eSeed eCtx eG eSf eSl : GoInterface) (heG : eG ≠ interface.nil)
      (heSf : eSf ≠ interface.nil) (heSl : eSl ≠ interface.nil) =>
    (@wpGenerateSignVerify _ _ _ _ hlc GF hExt semExt S' K' KS' E' hR M'
      HS HC hp ha hb HE mp T' C' G' CL' P' H' hoff
      seed sd hsd dsd st hv msg ctx m c hc opts ps dop eSeed eCtx eG eSf eSl heG heSf heSl :
      (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
          seed ↦*{dsd} ofU8 sd ∗ msg ↦* ofU8 m ∗ ctx ↦* ofU8 c ∗
          opts ↦*{dop} ps.map Prod.fst ∗ ([∗list] p ∈ ps, signOptionFn p.1 p.2) ∗
          globalAddr ErrInvalidSeedSize ↦□ eSeed ∗ globalAddr disabledRoot ↦□
            (array.mk 16 (ofU8 disabledBytes) : node) ∗
          globalAddr ErrStatefulDisabled ↦□ eSf ∗ globalAddr ErrStatelessDisabled ↦□ eSl ∗
          globalAddr ErrContextTooLong ↦□ eCtx ∗ globalAddr ErrGrindExhausted ↦□ eG :
          IProp GF) ⊢
        WP (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
            (Val #slice.nil)) {{ v,
          ∃ sk : Loc, ⌜v = PairV #sk #interface.nil⌝ ∗
          WP (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Sign"))
              (Val #msg)) (Val #ctx)) (Val #opts)) {{ w,
            ∃ (sig : GoSlice) (e : GoInterface), ⌜w = PairV #sig #e⌝ ∗
            (⌜e = interface.nil⌝ -∗
              WP (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"PubKey"))
                  (Val #())) {{ p,
                ∃ pk : Loc, ⌜p = #pk⌝ ∗
                WP (App (App (App (App (Val (@! Verify)) (Val #msg)) (Val #sig)) (Val #ctx))
                    (Val #pk)) {{ r, ⌜r = #true⌝ }} }}) }} }})
  trivial

end heap

section cache
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

-- Check the cached result independently of the transport, so elaboration
-- can use one heap instance when reading the nested cache predicates.
example [sync.Assumptions] (K : ShrincsCode) (KS : Sha256Code)
    (E : GenericSha256Executed) (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (G : GenerateCode) (HP : SliceToNodePtrContract (GF := GF))
    (MP : MaxProcsContract (GF := GF))
    (HC : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure) (hv : validStructure st)
    (CC : CacheCode) (opts : GoSlice) (f : GoFunc) (dop : DFrac)
    (eSeed eU : GoInterface) (heU : eU ≠ interface.nil) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ seed ↦*{dq} ofU8 sd ∗
        globalAddr ErrInvalidSeedSize ↦□ eSeed ∗ globalAddr ErrNodeCacheUnsupported ↦□ eU ∗
        opts ↦*{dop} [f] ∗ cacheOptionFn f : IProp GF) }}
      (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
        (Val #opts))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
        opts ↦*{dop} [f] ∗ if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
        if st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat then ⌜l = null ∧ e = eU⌝ else
        match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
        | .error _ => False
        | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗
            ∃ (once : sync.Once) (leaves : GoSlice) (cache : Loc),
              ⌜once.done'.v' ≠ W32 0⌝ ∗
              l ↦ { privateKeyOf seckey pubkey st once leaves with cache' := cache } ∗
              topCache once leaves (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 32 48)
                (DFrac.own 1) ∗
              if st.Depth' = W8 0 then ⌜cache = null⌝ else
                ⌜cache ≠ null⌝ ∗ ownCache st (BtcLean.Shrincs.slice sd 0 16)
                  (BtcLean.Shrincs.slice sd 32 48) cache }} :=
  wpGenerateKeyCached_of K KS E hR M T C G HP MP HC seed sd dq st hv CC opts f dop eSeed eU heU

set_option maxHeartbeats 400000 in
-- This application transports the cache, sync and slice definitions together.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : Sha256Code) (E : GenericSha256Executed) (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (S : sync.Assumptions)
    (hR : @RecordApprovedSpec _ _ _ _ HasLC.hasLC GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (hp : @SliceToNodePtrContract _ _ _ _ HasLC.hasLC GF (extendHeapGS hG nodeOfSlice))
    (mp : @MaxProcsContract _ _ _ _ HasLC.hasLC GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (CC : CacheCode) (G : GenerateCode) (CL : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty)) : True := by
  obtain ⟨-, K', KS', E', M', -, -, -⟩ := semanticsHypotheses_consistent hU K KS E M
  have CC' := cacheCode_extend nodeOfSlice hU CC
  have G' := generateCode_extend nodeOfSlice hU G
  have CL' := cloneCode_extend nodeOfSlice hU CL
  have T' := treeCode_extend nodeOfSlice hU T
  have C' := keyCode_extend nodeOfSlice hU C
  have S' := syncCode_extend nodeOfSlice hU S
  let semExt := semanticsExtend nodeOfSlice hU
  let hExt : HeapGS HasLC.hasLC GF := extendHeapGS hG nodeOfSlice
  let _ : go.Semantics := semExt
  have := fun (seed : GoSlice) (sd : List UInt8)
      (dq : DFrac) (st : Structure) (hv : validStructure st)
      (opts : GoSlice) (f : GoFunc) (dop : DFrac)
      (eSeed eU : GoInterface) (heU : eU ≠ interface.nil) =>
    (@wpGenerateKeyCached_of _ _ _ _ GF hExt semExt S' K' KS' E' hR M'
      T' C' G' hp mp CL' seed sd dq st hv CC' opts f dop eSeed eU heU :
      Iris.BI.BIBase.Entails _ _)
  trivial

end cache
end Perennial.ShrincsGo.SemanticsModel
