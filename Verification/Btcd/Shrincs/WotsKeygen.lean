import Shrincs.WotsPubKey
import Shrincs.WotsSecrets

/-!
  # WOTS public-key generation

  Go fills a zeroed array with the chain secrets, runs the chains from zero
  through step 15, and compresses the tips. Both proofs use the read-only
  package arrays chainStarts and chainEnds and the same slice conversion
  contract as wpChains. WOTS+C reads the seed and the tree structure from
  the same leaf secret. Its PRF address includes the shape and depth bytes.

  Checked claims:
  - wpWotsChains runs each chain from its secret start to the requested step.
  - wpWotsTWPubKey returns wotsTwPubkeyGen for the given keypair.
  - wpWotsCPubKey returns wotsCPubkeyGen for either supported shape.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The tip of WOTS-TW chain `i` of keypair `keypair`: the chain run from its
PRF-derived secret start through all 15 steps. -/
def wotsTwGenTip (sk pkSeed : List UInt8) (layer tree keypair i : Nat) : List UInt8 :=
  BtcLean.Shrincs.wotsTwChainIter
    (BtcLean.Shrincs.prf pkSeed sk (.wotsTwPrf layer tree keypair i)) 0 15 pkSeed layer tree
    keypair i

/-- The tip of WOTS+C chain `i` of the FXMSS leaf `(height, index)`: the chain
run from its PRF-derived secret start through all 15 steps. -/
def wotsCGenTip (sk pkSeed : List UInt8) (height index : Nat) (balanced : Bool) (depth i : Nat) :
    List UInt8 :=
  BtcLean.Shrincs.wotsCChainIter
    (BtcLean.Shrincs.prf pkSeed sk (.wotsCPrf height index balanced depth i)) 0 15 pkSeed height
    index i

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The 35 zero start positions allocated by the Go package remain read-only. -/
noncomputable abbrev chainStartsState : IProp GF :=
  globalAddr chainStarts ↦□ (array.mk 35 (List.replicate 35 (W32 0)) : GoArray w32 35)

/-- Given the concatenated PRF outputs, running the chains from step zero
leaves the concatenation of the nodes at positions `stop c`. -/
theorem wpWotsChains (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc) (pkSeed : List UInt8) (adrs : Loc) (layer idx ty w1 : Nat)
    (adr : Nat → Nat → BtcLean.Shrincs.Address)
    (hadr : ∀ c j, (adr c j).toBytes = BtcLean.Shrincs.Address.pack layer idx ty w1 c j)
    (sk : List UInt8) (prfAdr : Nat → BtcLean.Shrincs.Address)
    (x fr tos : GoSlice) (T : List w32) (dt : DFrac) (k : Nat) (stop : Nat → Nat)
    (hk : k ≤ 35) (hT : T.length = k)
    (hstop : ∀ c < k, (T.getD c 0).toNat = stop c ∧ stop c ≤ 15) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦ (array.mk 22 (ofU8 (adr 0 0).toBytes) : GoArray w8 22) ∗
        x ↦* ofU8 (BtcLean.Shrincs.concat ((List.range k).map fun c =>
          BtcLean.Shrincs.prf pkSeed sk (prfAdr c))) ∗
        fr ↦*{DfracDiscarded} List.replicate k (W32 0) ∗ tos ↦*{dt} T : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"chains"))
        (Val #adrs)) (Val #x)) (Val #fr)) (Val #tos))
    {{ RET #(); hasherRep marshaled t pkSeed ∗
        x ↦* ofU8 (BtcLean.Shrincs.concat ((List.range k).map fun c =>
          BtcLean.Shrincs.chainSteps (fun j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v)
            (BtcLean.Shrincs.prf pkSeed sk (prfAdr c)) 0 (stop c))) ∗ tos ↦*{dt} T }} := by
  iintro %Φ ⟨#Hpkg, Hr, Ha, Hx, Hf, Ht⟩ HΦ
  rw [hadr]
  set secret := fun c => BtcLean.Shrincs.prf pkSeed sk (prfAdr c) with hsecret
  have hlen : ∀ p ∈ (List.range k).map secret, p.length = 16 := by
    intro p hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact BtcLean.Shrincs.prf_length ..
  have hX : (BtcLean.Shrincs.concat ((List.range k).map secret)).length = 16 * k := by
    rw [BtcLean.Shrincs.concat_length_of_forall hlen]; simp [Nat.mul_comm]
  have hzero (c : Nat) (hc : c < k) : ((List.replicate k (W32 0)).getD c 0).toNat = 0 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_replicate]; rfl
  wp_apply wpChains marshaled H HP t pkSeed adrs layer idx ty w1 (DFrac.own 1) adr hadr x _
    fr (List.replicate k (W32 0)) DfracDiscarded tos T dt k hk hX (by simp) hT
    (by intro c hc; rw [hzero c hc, (hstop c hc).1]; exact ⟨Nat.zero_le _, (hstop c hc).2⟩)
    $$ [Hr Ha Hx Hf Ht] as ⟨Hr, -, Hx, -, Ht⟩
  · iframe
  have heq : ((List.range k).map fun c =>
      BtcLean.Shrincs.chainSteps (fun j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v)
        (BtcLean.Shrincs.slice (BtcLean.Shrincs.concat ((List.range k).map secret))
          (16 * c) (16 * c + 16)) ((List.replicate k (W32 0)).getD c 0).toNat
        ((T.getD c 0).toNat - ((List.replicate k (W32 0)).getD c 0).toNat)) =
      ((List.range k).map fun c =>
        BtcLean.Shrincs.chainSteps (fun j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v)
          (secret c) 0 (stop c)) := by
    apply List.map_congr_left
    intro c hc
    rw [List.mem_range] at hc
    have hchunk := ChainsModel.chunk_concat _ hlen c (by simp [hc])
    rw [ChainsModel.chunkAt, List.getElem_map, List.getElem_range] at hchunk
    rw [BtcLean.Shrincs.slice, Nat.add_sub_cancel_left, hchunk, hzero c hc, (hstop c hc).1,
      Nat.sub_zero]
  rw [heq]
  iapply HΦ
  iframe

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- A valid structure encodes its shape as a single bit. -/
theorem wotsStructure_eq (st : Structure) (hshape : st.Shape' = W8 0 ∨ st.Shape' = W8 1) :
    st = Structure.mk (if decide (st.Shape' = W8 1) then W8 1 else W8 0) st.Depth' := by
  obtain ⟨sh, d⟩ := st
  change sh = W8 0 ∨ sh = W8 1 at hshape
  rcases hshape with rfl | rfl <;> rfl

/-- The WOTS+C PRF address uses both bytes of the leaf secret's structure. -/
theorem wpWotsCSecretAddr (K : ShrincsCode) (h : w8) (i : w64) (st : Structure)
    (hshape : st.Shape' = W8 0 ∨ st.Shape' = W8 1) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! wotsCPRFAddr)) (Val #h)) (Val #i)) (Val #st)) (Val #(W32 0)))
    {{ RET #(array.mk 22 (ofU8 (BtcLean.Shrincs.Address.wotsCPrf h.toNat i.toNat
          (decide (st.Shape' = W8 1)) st.Depth'.toNat 0).toBytes) : GoArray w8 22); True }} := by
  have hwp := wpWotsCPRFAddr (GF := GF) K h i (decide (st.Shape' = W8 1)) st.Depth' (W32 0)
  rw [← wotsStructure_eq st hshape] at hwp
  exact hwp

/-- **`wotsTWPubKey` is the spec's WOTS-TW key generation.** On a hasher keyed
to `pkSeed`, `t.wotsTWPubKey(skSeed, layer, tree, keypair)` for a 16-byte
secret seed `sk` returns `wotsTwPubkeyGen sk pkSeed layer tree keypair`, and
gives the hasher and the seed back. -/
theorem wpWotsTWPubKey (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc)
    (pkSeed : List UInt8) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (layer : w8) (tree : w64) (keypair : w32) (hsk : sk.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainStartsState ∗ chainEndsState ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWPubKey"))
        (Val #skSeed)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsTwPubkeyGen sk pkSeed
          layer.toNat tree.toNat keypair.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, #Hstart, #Hend, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsTWPRFAddr K layer tree keypair (W32 0)
  rw [show zero_val (GoArray w8 560) = array.mk 560 (List.replicate 560 (W8 0)) from rfl]
  have wt := array_window (V := w8) (GF := GF) tips_ptr 560 0 560
    (List.replicate 560 (W8 0)) (DFrac.own 1) (by omega) le_rfl (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.nil_append,
    List.take_replicate, List.drop_replicate, Nat.zero_min, Nat.min_self, Nat.sub_self,
    List.replicate_zero, List.append_nil] at wt
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases wt $$ tips with ⟨Hxs, Hxw⟩
  wp_apply wpChainSecrets marshaled H t pkSeed prfAdrs_ptr layer.toNat tree.toNat
    BtcLean.Shrincs.slWotsTwPrf keypair.toNat (DFrac.own 1)
    (BtcLean.Shrincs.Address.wotsTwPrf layer.toNat tree.toNat keypair.toNat)
    (fun _ => rfl) skSeed sk dk hsk _ 35 (by decide)
    $$ [Hr prfAdrs Hsk Hxs] as ⟨Hr, -, Hsk, Hxs⟩
  · iframe
  wp_apply wpWotsTWHashAddr K layer tree keypair (W32 0) (W32 0)
  have ws := array_window (V := w32) (GF := GF) (globalAddr chainStarts) 35 0 35
    (List.replicate 35 (W32 0)) DfracDiscarded (by omega) (by omega) (by norm_num)
  have we := array_window (V := w32) (GF := GF) (globalAddr chainEnds) 35 0 35
    (List.replicate 35 (W32 15)) DfracDiscarded (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero,
    List.take_replicate, show min 35 35 = 35 from rfl] at ws we
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases ws $$ Hstart with ⟨Hfs, -⟩
  icases we $$ Hend with ⟨Hts, -⟩
  wp_apply wpWotsChains marshaled H HP t pkSeed adrs_ptr layer.toNat tree.toNat
    BtcLean.Shrincs.slWotsTwHash keypair.toNat
    (BtcLean.Shrincs.Address.wotsTwHash layer.toNat tree.toNat keypair.toNat)
    (fun _ _ => rfl) sk (BtcLean.Shrincs.Address.wotsTwPrf layer.toNat tree.toNat keypair.toNat)
    _ _ _ (List.replicate 35 (W32 15)) DfracDiscarded 35 (fun _ => 15)
    (by omega) (by simp)
    (by intro i hi; rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
        exact ⟨rfl, le_rfl⟩)
    $$ [Hr adrs Hxs Hfs Hts] as ⟨Hr, Hxs, -⟩
  · iframe
    isplitl
    · iexact Hfs
    · iexact Hts
  set tip := fun i => wotsTwGenTip sk pkSeed layer.toNat tree.toNat keypair.toNat i with htip
  have hPall : ∀ p ∈ (List.range 35).map tip, p.length = 16 := by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    exact BtcLean.Shrincs.wotsTwChainIter_length (BtcLean.Shrincs.prf_length ..) ..
  have hTlen : (BtcLean.Shrincs.concat ((List.range 35).map tip)).length = 560 := by
    rw [BtcLean.Shrincs.concat_length_of_forall hPall]; simp
  rw [show (fun c => BtcLean.Shrincs.chainSteps (fun j v => BtcLean.Shrincs.hashF pkSeed
      (.wotsTwHash layer.toNat tree.toNat keypair.toNat c j) v)
      (BtcLean.Shrincs.prf pkSeed sk (.wotsTwPrf layer.toNat tree.toNat keypair.toNat c))
      0 15) = tip from rfl]
  ihave tips := Hxw $$ %(ofU8 (BtcLean.Shrincs.concat ((List.range 35).map tip)))
    %(by simp [ofU8, hTlen]) Hxs
  wp_apply wpWotsTWCompress marshaled H t pkSeed tips_ptr _ layer tree keypair hTlen
    $$ [Hr tips] as ⟨Hr, tips⟩
  · iframe
  have hspec : BtcLean.Shrincs.wotsTwPubkeyGen sk pkSeed layer.toNat tree.toNat keypair.toNat =
      BtcLean.Shrincs.tSl pkSeed (.wotsTwPk layer.toNat tree.toNat keypair.toNat)
        (BtcLean.Shrincs.concat ((List.range 35).map tip)) := by
    rw [htip]; rfl
  rw [hspec]
  iapply HΦ
  iframe

/-- **`wotsCPubKey` is the spec's WOTS+C key generation.** On a hasher keyed
to `pkSeed`, `t.wotsCPubKey(ls, height, index)` for a 16-byte secret
seed `sk` returns `wotsCPubkeyGen sk pkSeed height index b depth`, where `b`
says whether the structure's shape is 1 and `depth` is its depth, and gives
the hasher and the seed back. -/
theorem wpWotsCPubKey (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc)
    (pkSeed : List UInt8) (ls : Loc) (sk : List UInt8) (dk : DFrac)
    (height : w8) (index : w64) (st : Structure) (hsk : sk.length = 16)
    (hshape : st.Shape' = W8 0 ∨ st.Shape' = W8 1) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainStartsState ∗ chainEndsState ∗
        ls ↦{dk} leafSecret.mk (array.mk 16 (ofU8 sk)) st : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCPubKey"))
        (Val #ls)) (Val #height)) (Val #index))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsCPubkeyGen sk pkSeed
          height.toNat index.toNat (decide (st.Shape' = W8 1)) st.Depth'.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        ls ↦{dk} leafSecret.mk (array.mk 16 (ofU8 sk)) st }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := K.structure_type; have := K.shape_type; have := K.leafSecret_type
  iintro %Φ ⟨#Hpkg, Hr, #Hstart, #Hend, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hsk
  iStructNamed Hsk
  wp_auto
  wp_apply wpWotsCSecretAddr K height index st hshape
  rw [show zero_val (GoArray w8 512) = array.mk 512 (List.replicate 512 (W8 0)) from rfl]
  have wt := array_window (V := w8) (GF := GF) tips_ptr 512 0 512
    (List.replicate 512 (W8 0)) (DFrac.own 1) (by omega) le_rfl (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.nil_append,
    List.take_replicate, List.drop_replicate, Nat.zero_min, Nat.min_self, Nat.sub_self,
    List.replicate_zero, List.append_nil] at wt
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases wt $$ tips with ⟨Hxs, Hxw⟩
  wp_apply wpChainSecrets marshaled H t pkSeed prfAdrs_ptr height.toNat index.toNat
    BtcLean.Shrincs.sfWotsCPrf
    ((if decide (st.Shape' = W8 1) then 1 else 0) * 2 ^ 24 + st.Depth'.toNat * 2 ^ 16) (DFrac.own 1)
    (BtcLean.Shrincs.Address.wotsCPrf height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat)
    (fun _ => rfl) (ls.[leafSecret, go!"seed"]) sk dk hsk _ 32 (by decide)
    $$ [Hr prfAdrs seed Hxs] as ⟨Hr, -, Hsk, Hxs⟩
  · iframe
  wp_apply wpWotsCHashAddr K height index (W32 0) (W32 0)
  have ws := array_window (V := w32) (GF := GF) (globalAddr chainStarts) 35 0 32
    (List.replicate 35 (W32 0)) DfracDiscarded (by omega) (by omega) (by norm_num)
  have we := array_window (V := w32) (GF := GF) (globalAddr chainEnds) 35 0 32
    (List.replicate 35 (W32 15)) DfracDiscarded (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero,
    List.take_replicate, show min 32 35 = 32 from rfl] at ws we
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases ws $$ Hstart with ⟨Hfs, -⟩
  icases we $$ Hend with ⟨Hts, -⟩
  wp_apply wpWotsChains marshaled H HP t pkSeed adrs_ptr height.toNat index.toNat
    BtcLean.Shrincs.sfWotsCHash 0
    (BtcLean.Shrincs.Address.wotsCHash height.toNat index.toNat)
    (fun _ _ => rfl) sk (BtcLean.Shrincs.Address.wotsCPrf height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat)
    _ _ _ (List.replicate 32 (W32 15)) DfracDiscarded 32 (fun _ => 15)
    (by omega) (by simp)
    (by intro i hi; rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
        exact ⟨rfl, le_rfl⟩)
    $$ [Hr adrs Hxs Hfs Hts] as ⟨Hr, Hxs, -⟩
  · iframe
    isplitl
    · iexact Hfs
    · iexact Hts
  set tip := fun i => wotsCGenTip sk pkSeed height.toNat index.toNat (decide (st.Shape' = W8 1))
    st.Depth'.toNat i with htip
  have hPall : ∀ p ∈ (List.range 32).map tip, p.length = 16 := by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    exact BtcLean.Shrincs.wotsCChainIter_length (BtcLean.Shrincs.prf_length ..) ..
  set T := BtcLean.Shrincs.concat ((List.range 32).map tip) with hT
  have hTlen : T.length = 512 := by
    rw [hT, BtcLean.Shrincs.concat_length_of_forall hPall]; simp
  wp_apply wpWotsCCompress marshaled H t pkSeed _ T (DFrac.own 1) height index (by omega)
    $$ [Hr Hxs] as ⟨Hr, Hxs⟩
  · iframe
  have hspec : BtcLean.Shrincs.wotsCPubkeyGen sk pkSeed height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat =
      BtcLean.Shrincs.tSf pkSeed (.wotsCPk height.toNat index.toNat) T := by
    rw [hT, htip]; rfl
  rw [hspec]
  iapply HΦ
  iframe
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end
end ShrincsGo
end Perennial
