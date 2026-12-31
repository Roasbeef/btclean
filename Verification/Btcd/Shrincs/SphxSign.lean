import Perennial.Golang.Theory.IfJoin
import Shrincs.WotsSign
import Shrincs.SlRoot
import Shrincs.TreeSign
import Shrincs.WorkerShares
import Shrincs.WorkerChunks
import BtcLean.Crypto.Shrincs.Hypertree

/-!
  # Signing the FORS digest and the five XMSS layers

  The worker pool writes the ten FORS signatures in disjoint windows
  and supplies the leaves of the first four XMSS layers. The final
  layer borrows its leaves from the cached top layer.

  Checked claims:
  * `wpSphxSign` writes the FORS and hypertree signatures in place.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The bottom FORS signature and the hypertree signature of its public
key occupy consecutive windows in the stateless signature. -/
def sphxSignature (dg skSeed pkSeed : List UInt8) (tree keypair : Nat) : List UInt8 :=
  let fs := BtcLean.Shrincs.forsSign dg skSeed pkSeed 0 tree keypair
  fs ++ BtcLean.Shrincs.hypertreeSign
    (BtcLean.Shrincs.forsPubkeyFromSig fs dg pkSeed 0 tree keypair) skSeed pkSeed tree keypair

private def layerTree (t : w64) : Nat → w64
  | 0 => t
  | j + 1 => layerTree t j >>> W64 9

private def layerLeaf (t : w64) (k : w32) : Nat → w32
  | 0 => k
  | j + 1 => W32 (uint.Z (layerTree t j &&& W64 511))

private theorem layerTree_succ (t : w64) (j : Nat) :
    (layerTree t (j + 1)).toNat = (layerTree t j).toNat >>> 9 := by
  rw [layerTree, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl

private theorem layerTree_top (t : w64) (ht : t.toNat < 2 ^ 36) :
    (layerTree t 4).toNat = 0 := by
  rw [layerTree_succ, layerTree_succ, layerTree_succ, layerTree_succ, layerTree]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem layerLeaf_succ (t : w64) (k : w32) (j : Nat) :
    (layerLeaf t k (j + 1)).toNat = (layerTree t j).toNat % 2 ^ 9 := by
  have h1 : (W64 511 : w64).toNat = 2 ^ 9 - 1 := rfl
  rw [layerLeaf]
  simp only [W32, uint.Z, BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofInt]
  omega

private theorem layerLeaf_lt (t : w64) (k : w32) (hk : k.toNat < 512) (j : Nat) :
    (layerLeaf t k j).toNat < 512 := by
  cases j with
  | zero => exact hk
  | succ j => rw [layerLeaf_succ]; omega

private def layerArray {α : Type} (z : α) (f : Nat → α) (n : Nat) : List α :=
  (List.range n).map f ++ List.replicate (5 - n) z

private theorem layerLookup {α : Type} (z : α) (f : Nat → α) (n i : Nat) (hi : i < n) :
    (layerArray z f n)[i]? = some (f i) := by
  rw [layerArray, List.getElem?_append_left (by simpa using hi)]
  simp [hi]

private theorem layerNext {α : Type} (z : α) (f : Nat → α) (n : Nat) (hn : n < 5) :
    (layerArray z f n)[n]? = some z := by
  rw [layerArray, List.getElem?_append_right (by simp), List.length_map, List.length_range,
    Nat.sub_self, show 5 - n = (5 - (n + 1)) + 1 by omega, List.replicate_succ]; rfl

private theorem layerStep {α : Type} (z : α) (f : Nat → α) (n : Nat) (hn : n < 5) :
    (layerArray z f n).set n (f n) = layerArray z f (n + 1) := by
  rw [layerArray, List.set_append_right _ _ (by simp), List.length_map, List.length_range,
    Nat.sub_self, show 5 - n = (5 - (n + 1)) + 1 by omega, List.replicate_succ,
    layerArray, List.range_succ, List.map_append, List.append_assoc]
  rfl

private theorem sphxRem (y : w64) (a : Nat) (h : sint.Z y = (a : Int)) :
    sint.Z (BitVec.srem y (W64 512)) = ((a % 512 : Nat) : Int) := by
  unfold sint.Z at *
  rw [BitVec.toInt_srem, h, Int.tmod_eq_emod_of_nonneg (by omega),
    show (W64 512).toInt = 512 from rfl]
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

private theorem splitLayer (s : GoSlice) (P B : List w8) (r : Nat) (hr : r < 5)
    (hp : P.length = r * 704) (hl : sint.Z s.len = 3520) :
    (s ↦* (P ++ B.drop (r * 704)) : IProp GF) ⊢
      iprop(chunk (GF := GF) s 704 r ↦* (B.drop (r * 704)).take 704 ∗
        ∀ Z : List w8, ⌜Z.length = 704⌝ -∗ chunk (GF := GF) s 704 r ↦* Z -∗
          s ↦* (P ++ Z ++ B.drop ((r + 1) * 704))) := by
  have lo := sint_W64_nat (r * 704) (by omega)
  have hi := sint_W64_nat (r * 704 + 704) (by omega)
  have spl (a : List w8) (b : List w8) :=
    ownSlice_slice (GF := GF) (V := w8) (W64 ((r * 704 : Nat) : Int))
      (W64 ((r * 704 + 704 : Nat) : Int)) s (DFrac.own 1) (P ++ a ++ b)
      ⟨by omega, by omega, by omega⟩
  have spl' (a : List w8) (ha : a.length = 704) (b : List w8) :
      (s ↦* (P ++ a ++ b) : IProp GF) ⊣⊢
        iprop(slice.slice s w8 (W64 0) (W64 ((r * 704 : Nat) : Int)) ↦* P ∗
          chunk (GF := GF) s 704 r ↦* a ∗
          slice.slice s w8 (W64 ((r * 704 + 704 : Nat) : Int)) s.len ↦* b) := by
    have h := spl a b
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega),
      subslice, List.drop_take, Nat.add_sub_cancel_left, List.append_assoc,
      List.take_left' hp, List.drop_left' hp, List.take_left' ha,
      ← List.append_assoc, List.drop_left' (by simp [hp, ha])] at h
    exact h
  iintro H
  ihave %Hl := ownSlice_len _ _ _ $$ H
  have hb : 704 ≤ (B.drop (r * 704)).length := by
    have : (P ++ B.drop (r * 704)).length = (sint.Z s.len).toNat := Hl.1
    rw [List.length_append] at this
    omega
  have hw := spl' ((B.drop (r * 704)).take 704) (by rw [List.length_take, Nat.min_eq_left hb])
    ((B.drop (r * 704)).drop 704)
  rw [List.append_assoc, List.take_append_drop] at hw
  icases hw.1 $$ H with ⟨Hp, Hw, Hs⟩
  iframe
  iintro %Z %hz HZ
  rw [List.drop_drop, Nat.succ_mul]
  iapply (spl' Z hz _).2
  iframe

-- The linter cannot see the name that `irename` gives the inaccessible Iris range counter.
set_option linter.unusedTactic false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
-- The translated body includes the parallel callback and the three serial loops.
/-- Signing a FORS digest fills the signature buffer and returns both
seeds, the digest and the cached top layer unchanged. -/
theorem wpSphxSign (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HP : SliceToNodePtrContract (GF := GF))
    (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (sig : GoSlice) (bs : List w8) (pk sk : Loc) (pkSeed skSeed : List UInt8)
    (dp dk : DFrac) (digest : GoSlice) (dg : List UInt8) (dd : DFrac)
    (tree : w64) (keypair : w32) (top : GoSlice) (dt : DFrac)
    (hbs : bs.length = 5760) (hpk : pkSeed.length = 16) (hsk : skSeed.length = 16)
    (_hd : dg.length = 17) (ht : tree.toNat < 2 ^ 36) (hk : keypair.toNat < 512) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ sig ↦* bs ∗
        pk ↦{dp} (array.mk 16 (ofU8 pkSeed) : node) ∗
        sk ↦{dk} (array.mk 16 (ofU8 skSeed) : node) ∗ digest ↦*{dd} ofU8 dg ∗
        top ↦*{dt} topLeaves skSeed pkSeed : IProp GF) }}
      (App (App (App (App (App (App (App (Val (@! sphxSign)) (Val #sig)) (Val #pk))
        (Val #sk)) (Val #digest)) (Val #tree)) (Val #keypair)) (Val #top))
    {{ RET #(); sig ↦* ofU8 (sphxSignature dg skSeed pkSeed tree.toNat keypair.toNat) ∗
        pk ↦{dp} (array.mk 16 (ofU8 pkSeed) : node) ∗
        sk ↦{dk} (array.mk 16 (ofU8 skSeed) : node) ∗ digest ↦*{dd} ofU8 dg ∗
        top ↦*{dt} topLeaves skSeed pkSeed }} := by
  -- The kernel checks the entire translated body. Limit unfolding while running the tactics.
  set_option maxRecDepth 640 in
    have K := H.code
    have := HS.low; have := HS.high
    have := K.node_type; have := K.hasher_type; have := K.address_type; have := K.sphxSign_unfold
    iintro %Φ ⟨#Hpkg, #Hstart, #Hend, Hs, Hpk, Hsk, Hd, Htop⟩ HΦ
    wp_func_call
    wp_call
    wp_auto
    have wi := array_window (V := w32) (GF := GF) idx_ptr 10 0 10 (zero_val (GoArray w32 10)).arr
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
      List.nil_append] at wi
    icases wi $$ idx with ⟨His, Hiw⟩
    rw [show sint.Z (W64 0) = 0 from rfl]
    wp_apply wpBase2b K _ _ dd (W64 13) _ (List.take 10 (zero_val (GoArray w32 10)).arr)
      (by decide) (by decide) $$ [Hd His] with ⟨Hd, His⟩
    · iframe
    rw [TxscriptCrypto.toU8_ofU8,
      show (List.take 10 (List.replicate 10 (zero_val w32))).length = 10 by simp]
    set D := BtcLean.Shrincs.base2b dg 13 10 with hD
    have hDlen : D.length = 10 := BtcLean.Shrincs.base2b_length ..
    have hDlt : ∀ d ∈ D, d < 2 ^ 13 := fun d hd => BtcLean.Shrincs.base2b_lt _ _ _ d hd
    ihave Hidx := Hiw $$ %_ %(by simp [hDlen]) His
    rw [show List.drop 10 (zero_val (GoArray w32 10)).arr = [] from rfl, List.append_nil]
    rw [show zero_val (GoArray w64 5) = array.mk 5 (layerArray (W64 0) (layerTree tree) 0) from rfl,
      show zero_val (GoArray w32 5) =
        array.mk 5 (layerArray (W32 0) (layerLeaf tree keypair) 0) from rfl]
    icases array_acc (V := w64) trees_ptr (sint.Z (W64 0)) _ 5
      (array.mk 5 (layerArray (W64 0) (layerTree tree) 0)) (W64 0) (by decide) (by rfl)
        $$ trees with ⟨Ht, HT⟩
    icases array_acc (V := w32) leaves_ptr (sint.Z (W64 0)) _ 5
      (array.mk 5 (layerArray (W32 0) (layerLeaf tree keypair) 0)) (W32 0) (by decide) (by rfl)
        $$ leaves with ⟨Hl, HL⟩
    wp_auto
    ihave trees := HT $$ %_ Ht
    ihave leaves := HL $$ %_ Hl
    rw [show (sint.Z (W64 0)).toNat = 0 from rfl]
    ihave IH : iprop(∃ (jv : w64),
      "j" ∷ j_ptr ↦ jv ∗
      "trees" ∷ trees_ptr ↦ (array.mk 5
        (layerArray (W64 0) (layerTree tree) (sint.Z jv).toNat) : GoArray w64 5) ∗
      "leaves" ∷ leaves_ptr ↦ (array.mk 5
        (layerArray (W32 0) (layerLeaf tree keypair) (sint.Z jv).toNat) : GoArray w32 5) ∗
      "%hj" ∷ ⌜1 ≤ sint.Z jv ∧ sint.Z jv ≤ 5⌝) $$ [j trees leaves]
    · iexists (W64 1)
      rw [show (sint.Z (W64 1)).toNat = 1 from rfl,
        ← layerStep _ (layerTree tree) 0 (by decide),
        ← layerStep _ (layerLeaf tree keypair) 0 (by decide), layerTree, layerLeaf]
      iframe
      ipureintro; decide
    wp_for IH
    have h5 : sint.Z (W64 5) = 5 := rfl
    rw [h5]
    wp_if_destruct
    · have hjp : sint.Z (jv - W64 1) = sint.Z jv - 1 := by word
      have hb : 0 ≤ sint.Z (jv - W64 1) ∧ sint.Z (jv - W64 1) < 5 := by omega
      have hb' : 0 ≤ sint.Z jv ∧ sint.Z jv < 5 := by omega
      set a := (sint.Z (jv - W64 1)).toNat with ha
      have hja : (sint.Z jv).toNat = a + 1 := by omega
      have hL := layerLookup (W64 0) (layerTree tree) (sint.Z jv).toNat a (by omega)
      simp only [hb, _root_.and_self, ↓reduceIte]
      icases array_acc (V := w64) trees_ptr (sint.Z (jv - W64 1)) _ 5
        (array.mk 5 (layerArray (W64 0) (layerTree tree) (sint.Z jv).toNat)) _ hb.1 hL
        $$ trees with ⟨Ht, HT⟩
      icases array_acc (V := w32) leaves_ptr (sint.Z jv) _ 5
        (array.mk 5 (layerArray (W32 0) (layerLeaf tree keypair) (sint.Z jv).toNat)) _ hb'.1
        (layerNext (W32 0) (layerLeaf tree keypair) _ (by omega)) $$ leaves with ⟨Hl, HL⟩
      wp_auto
      simp only [hb', _root_.and_self, ↓reduceIte]
      wp_auto
      simp only [hb, _root_.and_self, ↓reduceIte]
      wp_auto
      ihave trees := HT $$ %_ Ht
      ihave leaves := HL $$ %_ Hl
      rw [← ha, set_of_lookup hL]
      icases array_acc (V := w64) trees_ptr (sint.Z jv) _ 5
        (array.mk 5 (layerArray (W64 0) (layerTree tree) (sint.Z jv).toNat)) _ hb'.1
        (layerNext (W64 0) (layerTree tree) _ (by omega)) $$ trees with ⟨Ht, HT⟩
      simp only [hb', _root_.and_self, ↓reduceIte]
      wp_auto
      ihave trees := HT $$ %_ Ht
      wp_for_post
      have hjs : sint.Z (jv + W64 1) = sint.Z jv + 1 := by word
      iframe
      iexists (jv + W64 1)
      rw [show (sint.Z (jv + W64 1)).toNat = (sint.Z jv).toNat + 1 by omega,
        ← layerStep _ (layerTree tree) _ (by omega),
          ← layerStep _ (layerLeaf tree keypair) _ (by omega),
        hja, layerLeaf, layerTree]
      iframe
      ipureintro; omega
    rw [show (sint.Z jv).toNat = 5 by omega]
    ihave %Hlen := ownSlice_len _ _ _ $$ Hs
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
    have hlen : sint.Z sig.len = 5760 := by
      have : bs.length = (sint.Z sig.len).toNat := Hlen.1
      omega
    have hz : sint.Z (W64 0) = 0 := rfl
    have h2240 : sint.Z (W64 2240) = 2240 := rfl
    have hsig : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 2240) ∧
        sint.Z (W64 2240) ≤ sint.Z sig.cap := by omega
    simp only [hsig, _root_.and_self, ↓reduceIte]
    wp_auto
    have sp (B : List w8) := ownSlice_split_all (GF := GF) (V := w8) (W64 2240) sig
      (DFrac.own 1) B ⟨by omega, by omega⟩
    simp only [show sint.nat (W64 2240) = 2240 from rfl] at sp
    icases (sp bs).1 $$ Hs with ⟨Hfs, Hht⟩
    set fs := slice.slice sig w8 (W64 0) (W64 2240) with hfs
    let F : DFrac → IProp GF := fun d => iprop(skSeed_ptr ↦{d} sk ∗ tree_ptr ↦{d} tree ∗
      keypair_ptr ↦{d} keypair ∗ forsSig_ptr ↦{d} fs ∗
      idx_ptr ↦{d} (array.mk 10 (D.map (fun d => BitVec.ofNat 32 d)) : GoArray w32 10) ∗
      trees_ptr ↦{d} (array.mk 5 (layerArray (W64 0) (layerTree tree) 5) : GoArray w64 5))
    let G : DFrac → IProp GF := fun d => iprop(sk ↦{d} (array.mk 16 (ofU8 skSeed) : node))
    obtain ⟨count, hcount⟩ : ∃ m : Nat, m = 2058 := ⟨2058, rfl⟩
    obtain ⟨u, hu⟩ := splitWorkers F count (by omega) (DFrac.own 1)
    obtain ⟨v, hv⟩ := splitWorkers G count (by omega) dk
    ihave Hptr := hu.1 $$ [skSeed tree keypair forsSig Hidx trees]
    · unfold F; iframe
    ihave Hseed := hv.1 $$ Hsk
    -- Only the first ten jobs own mutable windows of the signature buffer.
    let B := fun i => ((bs.take 2240).drop (i * 224)).take 224
    let C := fun i =>
      let x := i * 2 ^ 13 + D.getD i 0
      ofU8 (BtcLean.Shrincs.forsSkGen skSeed pkSeed 0 tree.toNat keypair.toNat x ++
        BtcLean.Shrincs.concat ((List.range 13).map fun j =>
          BtcLean.Shrincs.forsNode skSeed ((x >>> j) ^^^ 1) j pkSeed 0 tree.toNat keypair.toNat))
    let W := fun (b : Nat → List w8) (i : Nat) =>
      (chunk (GF := GF) fs 224 i ↦* b i : IProp GF)
    let R := fun b i => iprop(F (u i) ∗ G (v i) ∗ if i < 10 then W b i else emp)
    let roots := fun i => BtcLean.Shrincs.forsNode skSeed i 13 pkSeed 0 tree.toNat keypair.toNat
    let N := fun i => if i < 10 then roots i else
      BtcLean.Shrincs.xmssNode skSeed ((i - 10) % 512) 0 pkSeed ((i - 10) / 512)
        (layerTree tree ((i - 10) / 512)).toNat
    have fslen : sint.Z fs.len = (10 * 224 : Nat) := by rw [hfs]; rfl
    have hb : ∀ i < 10, (B i).length = 224 := by
      intro i hi
      simp only [B, List.length_take, List.length_drop, hbs]
      omega
    have hc : ∀ i < 10, (C i).length = 224 := by
      intro i hi
      simp only [C, ofU8, List.length_map, List.length_append, BtcLean.Shrincs.forsSkGen,
        BtcLean.Shrincs.prf_length]
      rw [BtcLean.Shrincs.concat_length_of_forall (n := 16) (by
        simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact BtcLean.Shrincs.forsNode_length ..)]
      simp
    have he (b : Nat → List w8) : iprop([∗list] i ∈ List.range count, R b i) ⊣⊢
        iprop(([∗list] i ∈ List.range count, F (u i)) ∗
          ([∗list] i ∈ List.range count, G (v i)) ∗ ([∗list] i ∈ List.range 10, W b i)) := by
      refine BigSepL.bigSepL_sep_eqv.trans (sep_congr .rfl ?_)
      refine BigSepL.bigSepL_sep_eqv.trans (sep_congr .rfl ?_)
      exact (workerPrefix (W b) 10 count (by omega)).symm
    ihave Hw := (ownChunks (GF := GF) fs (DFrac.own 1) 10 224 (by decide) fslen
      (bs.take 2240) (by simp [hbs])).1 $$ Hfs
    wp_apply PL pk pkSeed dp (W64 2058) count _ (R B) (R C) N (by rw [hcount]; rfl) hpk (by omega)
      $$ [Hpk Hptr Hseed Hw] as %xs ⟨Hpk, HR, Hxs⟩
    · iframe
      isplitl [Hptr Hseed Hw]
      · iapply (he B).2; unfold W B; iframe
      imodintro
      iintro %t %x %hx %Ψ Hr ⟨HF, Hsk, Hout⟩ HΨ
      unfold F G
      icases HF with ⟨skSeed, tree, keypair, forsSig, Hidx, trees⟩
      wp_auto
      have hx10 : sint.Z (W64 10) = 10 := rfl
      rw [hx10]
      wp_if_destruct
      · set f := (sint.Z x).toNat with hf
        have hf10 : f < 10 := by omega
        have hfD : f < D.length := by omega
        have hDf := hDlt _ (List.getElem_mem hfD)
        have hfx : (W32 (sint.Z x)).toNat = f := by
          simp only [W32, BitVec.toNat_ofInt]; omega
        have hoff : sint.Z (x * W64 224) = (f * 224 : Nat) := by word
        have hcap : sint.Z fs.cap ≥ 2240 := by rw [hfs]; simp only [slice.slice]; word
        have h1 : 0 ≤ sint.Z (x * W64 224) ∧ sint.Z (x * W64 224) ≤ sint.Z fs.len ∧
            sint.Z fs.len ≤ sint.Z fs.cap := by omega
        simp only [h1, _root_.and_self, ↓reduceIte]
        wp_auto
        have h2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 224) ∧
            sint.Z (W64 224) ≤ sint.Z (fs.cap - x * W64 224) := by
          rw [hz, show sint.Z (W64 224) = 224 from rfl]; word
        simp only [h2, _root_.and_self, ↓reduceIte]
        rw [slice_slice _ _ _ _ _ (by omega)]
        rw [show x * W64 224 + W64 0 = W64 ((f * 224 : Nat) : Int) by word,
          show x * W64 224 + W64 224 = W64 ((f * 224 + 224 : Nat) : Int) by word]
        wp_auto
        have hzj : sint.Z (W64 (uint.Z (W32 (sint.Z x)))) = (f : Int) := by
          rw [uint.Z, hfx]; word
        have hbidx : 0 ≤ sint.Z (W64 (uint.Z (W32 (sint.Z x)))) ∧
            sint.Z (W64 (uint.Z (W32 (sint.Z x)))) < 10 := by omega
        simp only [hbidx, _root_.and_self, ↓reduceIte]
        have hmap : (D.map (fun d => BitVec.ofNat 32 d))[f]? = some (BitVec.ofNat 32 D[f]) := by
          simp [hfD]
        icases array_acc (V := w32) idx_ptr (sint.Z (W64 (uint.Z (W32 (sint.Z x))))) _ 10
          (array.mk 10 (D.map (fun d => BitVec.ofNat 32 d))) _ hbidx.1
          (by rw [hzj]; exact hmap) $$ Hidx with ⟨Hf, Hidx⟩
        wp_auto
        ihave Hidx := Hidx $$ %_ Hf
        rw [hzj, Int.toNat_natCast, set_of_lookup hmap]
        have hleaf : (W32 (sint.Z x) <<< W64 13 + BitVec.ofNat 32 D[f]).toNat =
            f * 2 ^ 13 + D.getD f 0 := by
          rw [List.getD_eq_getElem _ _ hfD, BitVec.toNat_add, BitVec.shiftLeft_eq',
            BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hfx, show (W64 13).toNat = 13 from rfl,
            BitVec.toNat_ofNat]
          omega
        have hshift : (W32 (sint.Z x) <<< W64 13 + BitVec.ofNat 32 D[f]).toNat >>> 13 =
            (W32 (sint.Z x)).toNat := by
          rw [hleaf, Nat.shiftRight_eq_div_pow, hfx, List.getD_eq_getElem _ _ hfD]
          omega
        rw [ite_eq_left hf10]
        unfold W chunk
        wp_apply wpForsTreeSign marshaledSha256 H HS t pkSeed _ (B f) sk skSeed _
          _ _ tree keypair hsk (hb f hf10) (by omega) hshift $$ [Hr Hout Hsk] as ⟨Hr, Hout, Hsk⟩
        · iframe
        wp_auto
        rw [hleaf, hfx]
        simp only [N, hf10, ↓reduceIte, roots]
        iapply HΨ $$ Hr
        unfold R F G
        rw [ite_eq_left hf10]
        unfold W chunk C
        iframe
      · set p := (sint.Z x).toNat with hp
        have hp10 : ¬p < 10 := by omega
        set y := x - W64 10 with hy
        have hy' : sint.Z y = ((p - 10 : Nat) : Int) := by word
        set row := BitVec.sdiv y (W64 512) with hrow
        have hjr : sint.Z row = (((p - 10) / 512 : Nat) : Int) := by word
        have hbr : 0 ≤ sint.Z row ∧ sint.Z row < 5 := by omega
        simp only [hbr, _root_.and_self, ↓reduceIte]
        have look := layerLookup (W64 0) (layerTree tree) 5 (sint.Z row).toNat (by omega)
        icases array_acc (V := w64) trees_ptr (sint.Z row) _ 5
          (array.mk 5 (layerArray (W64 0) (layerTree tree) 5)) _ hbr.1 look
          $$ trees with ⟨Ht, HT⟩
        wp_auto
        ihave trees := HT $$ %_ Ht
        rw [set_of_lookup look]
        wp_apply wpWotsTWPubKey marshaledSha256 H HP t pkSeed sk skSeed _ _ _ _ hsk
          $$ [Hr Hsk] as ⟨Hr, Hsk⟩
        · iframe; isplit; · iexact Hstart
          iexact Hend
        have hi : (W8 (sint.Z row)).toNat = (p - 10) / 512 := by
          simp only [W8, BitVec.toNat_ofInt]; omega
        have hrem : sint.Z (BitVec.srem y (W64 512)) = (((p - 10) % 512 : Nat) : Int) := by
          exact sphxRem y (p - 10) hy'
        have hi' : (W32 (sint.Z (BitVec.srem y (W64 512)))).toNat = (p - 10) % 512 := by
          simp only [W32, BitVec.toNat_ofInt]; omega
        rw [hi]
        simp only [hi', hjr, Int.toNat_natCast, N, hp10, ↓reduceIte, BtcLean.Shrincs.xmssNode]
        iapply HΨ $$ Hr
        unfold R F G
        rw [ite_eq_right hp10]
        iframe
    -- Reassemble the ten FORS outputs and recover the shared input slices.
    icases (he C).1 $$ HR with ⟨Hptr, Hseed, Hw⟩
    ihave Hsk := hv.2 $$ Hseed
    icases hu.2 $$ Hptr with ⟨skSeed, tree, keypair, forsSig, Hidx, trees⟩
    unfold G
    ihave Hfs := (ownChunkRows (GF := GF) fs (DFrac.own 1) 10 224 (by decide) fslen C hc).2 $$ Hw
    wp_apply wpNewHasher K H.sha H.generic M pk pkSeed dp $$ [Hpk] as %t ⟨Hpk, Hr⟩
    · iframe
    ihave %Hxl := ownSlice_len _ _ _ $$ Hxs
    ihave %Hxw := ownSlice_wf _ _ _ $$ Hxs
    have hxl : sint.Z xs.len = 2058 := by
      have : (nodeRow count N).length = (sint.Z xs.len).toNat := Hxl.1
      simp only [nodeRow, List.length_map, List.length_range] at this
      omega
    have h10 : sint.Z (W64 10) = 10 := rfl
    have hxr : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 10) ∧
        sint.Z (W64 10) ≤ sint.Z xs.cap := by omega
    simp only [hxr, _root_.and_self, ↓reduceIte]
    wp_auto
    rename_i ikey_ptr
    irename : (ikey_ptr ↦ zero_val w64 : IProp GF) => ikey
    set rows := slice.slice xs (GoArray w8 16) (W64 0) (W64 10) with hrows
    have hrowslen : sint.Z rows.len = 10 := by rw [hrows]; rfl
    have href (i : Int) : sliceIndexRef node i rows = sliceIndexRef node i xs := by
      -- Rewriting just the base pointer avoids evaluating the full slice representation.
      rw [hrows]
      exact congrArg (arrayIndexRef node i) (go.arrayIndexRef_0 (GoArray w8 16) xs.ptr)
    have hPr (n : Nat) : ∀ p ∈ (List.range n).map roots, p.length = 16 := by
      intro p hp
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
      exact BtcLean.Shrincs.forsNode_length ..
    ihave JH : iprop(∃ (k kk : w64),
        "i" ∷ i_ptr ↦ k ∗ "ikey" ∷ ikey_ptr ↦ kk ∗
        "Hxs" ∷ xs ↦* nodeRow count N ∗
        "roots" ∷ roots_ptr ↦ (array.mk 160
          (ofU8 (BtcLean.Shrincs.concat ((List.range (sint.Z k).toNat).map roots)) ++
            List.replicate (160 - 16 * (sint.Z k).toNat) (W8 0)) : GoArray w8 160) ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 10⌝) $$ [i ikey Hxs roots]
    · iexists _, _
      iframe
      rw [hz, Int.toNat_zero, show zero_val (GoArray w8 160) =
        array.mk 160 (ofU8 (BtcLean.Shrincs.concat ((List.range 0).map roots)) ++
          List.replicate (160 - 16 * 0) (W8 0)) from rfl]
      iframe
      ipureintro; omega
    wp_for JH
    by_cases hlt : sint.Z k < sint.Z rows.len
    · have hbk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z rows.len := ⟨Hk.1, hlt⟩
      set a := (sint.Z k).toNat with ha
      have ha10 : a < 10 := by omega
      simp only [hlt, _root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [hbk, _root_.and_self, ↓reduceIte]
      rw [href]
      wp_apply wp_load_slice_index (t := node.ty) xs (sint.Z k) _ _
        (array.mk 16 (ofU8 (roots a))) Hk.1 $$ [Hxs] with Hxs
      · iframe
        ipureintro
        rw [← ha, nodeRowLookup _ _ _ (by omega)]
        simp only [N, ha10, ↓reduceIte]
      have hlo : k * W64 16 = W64 ((16 * a : Nat) : Int) := by word
      have hzlo := sint_W64_nat (16*a) (by omega)
      rw [hlo]
      have hbound : 0 ≤ sint.Z (W64 ((16 * a : Nat) : Int)) ∧
          sint.Z (W64 ((16 * a : Nat) : Int)) ≤ sint.Z (W64 160) ∧
          sint.Z (W64 160) ≤ 160 := by rw [show sint.Z (W64 160) = 160 from rfl]; omega
      simp only [hbound, _root_.and_self, ↓reduceIte]
      wp_auto
      have hBl : (ofU8 (BtcLean.Shrincs.concat ((List.range a).map roots)) ++
          List.replicate (160 - 16 * a) (W8 0)).length = 160 := by
        simp only [List.length_append, List.length_replicate, ofU8, List.length_map,
          BtcLean.Shrincs.concat_length_of_forall (hPr a), List.length_range]
        omega
      wp_apply wpCopyArrayInto roots_ptr 160 (16 * a) _ root_ptr 16 (ofU8 (roots a))
        (DFrac.own 1) hBl (by simp [ofU8, roots, BtcLean.Shrincs.forsNode_length])
        (by omega) (by norm_num) $$ [roots root] as %_ ⟨roots, -⟩
      · iframe
      rw [tips_step 160 _ (hPr a) (roots a) a (by omega) (by simp),
        show (List.range a).map roots ++ [roots a] = (List.range (a + 1)).map roots by
          rw [List.range_succ, List.map_append, List.map_singleton]]
      wp_for_post
      iframe
      iexists (k + W64 1), k
      rw [show sint.Z (k + W64 1) = sint.Z k + 1 by word,
        show (sint.Z k + 1).toNat = a + 1 by omega]
      iframe
      ipureintro; omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wpForsRootsAddr K (W8 0) tree keypair
    rw [show (sint.Z k).toNat = 10 by omega]
    -- Keep the FORS roots abstract while normalizing the array and slice bounds.
    generalize hTe : BtcLean.Shrincs.concat ((List.range 10).map roots) = T
    have hT := hTe.symm
    rw [show 160 - 16 * 10 = 0 from rfl, List.replicate_zero, List.append_nil]
    have hTlen : T.length = 160 := by
      rw [hT, BtcLean.Shrincs.concat_length_of_forall (hPr 10)]; simp
    have hTo : (ofU8 T).length = 160 := by simp [ofU8, hTlen]
    have wt := array_window (V := w8) (GF := GF) roots_ptr 160 0 160 (ofU8 T)
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
      List.nil_append] at wt
    rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
    icases wt $$ roots with ⟨Hts, Htw⟩
    rw [List.take_of_length_le (by omega : (ofU8 T).length ≤ 160)]
    wp_apply wpTweakRep marshaledSha256 H t pkSeed adrs_ptr _ (DFrac.own 1) _ T (DFrac.own 1)
      (by omega) $$ [Hr adrs Hts] as ⟨Hr, Ha, Hts⟩
    · iframe
    let msg := BtcLean.Shrincs.tK pkSeed (.forsRoots 0 tree.toNat keypair.toNat) T
    have hm : msg.length = 16 := BtcLean.Shrincs.tK_length ..
    have hmsg : (BtcLean.Sha256.sha256 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++
        (BtcLean.Shrincs.Address.forsRoots 0 tree.toNat keypair.toNat).toBytes ++ T)).take 16 =
        msg := rfl
    rw [hmsg]
    wp_auto
    have htail : 0 ≤ sint.Z (W64 2240) ∧ sint.Z (W64 2240) ≤ sint.Z sig.len ∧
        sint.Z sig.len ≤ sint.Z sig.cap := by omega
    simp only [htail, _root_.and_self, ↓reduceIte]
    wp_auto
    set dst := slice.slice sig w8 (W64 2240) sig.len with hdst
    have hdlen : sint.Z dst.len = 3520 := by rw [hdst]; simp only [slice.slice]; word
    ihave %Hdw := ownSlice_wf _ _ _ $$ Hht
    let Y := BtcLean.Shrincs.hypertreeSign msg skSeed pkSeed tree.toNat keypair.toNat
    have hY : Y = BtcLean.Shrincs.hypertreeSign msg skSeed pkSeed tree.toNat keypair.toNat :=
      rfl
    clear_value Y
    let L := fun j => layerLeaf tree keypair j
    let U := fun j => layerTree tree j
    -- The completed prefix and the remaining layers together give the full signature.
    ihave LH : iprop(∃ (r : w8) (mm pre : List UInt8),
        "ri" ∷ «$range_i_ptr» ↦ r ∗
        "m" ∷ m_ptr ↦ (array.mk 16 (ofU8 mm) : node) ∗
        "Hr" ∷ hasherRep marshaledSha256 t pkSeed ∗
        "Hht" ∷ dst ↦* (ofU8 pre ++ (bs.drop 2240).drop (r.toNat * 704)) ∗
        "%Hinv" ∷ ⌜r.toNat ≤ 5 ∧ mm.length = 16 ∧ pre.length = r.toNat * 704 ∧
          Y = pre ++ BtcLean.Shrincs.hypertreeSignLoop skSeed pkSeed r.toNat
            (5 - r.toNat) mm (U r.toNat).toNat (L r.toNat).toNat⌝)
        $$ [«$range_i» m Hr Hht]
    · iexists (W8 0), msg, []
      simp only [show (W8 0).toNat = 0 from rfl, Nat.zero_mul, List.drop_zero,
        show ofU8 [] = [] from rfl, List.nil_append (List.drop 2240 bs)]
      iframe
      ipureintro
      refine ⟨by decide, hm, rfl, ?_⟩
      rw [hY, List.nil_append, show U 0 = tree from rfl, show L 0 = keypair from rfl]
      rfl
    wp_for LH
    by_cases hlt : uint.Z r < uint.Z (W8 5)
    · have hr : r.toNat < 5 := by simpa [uint.Z] using hlt
      simp only [hlt, _root_.decide_true, ↓reduceIte]
      wp_auto
      have hlo : W64 (uint.Z r) * W64 704 = W64 ((r.toNat * 704 : Nat) : Int) := by
        apply BitVec.eq_of_toNat_eq
        simp only [uint.Z, W64, BitVec.toNat_mul, BitVec.toNat_ofInt]
        push_cast
        omega
      rw [hlo]
      have hlo' := sint_W64_nat (r.toNat * 704) (by omega)
      have hb1 : 0 ≤ sint.Z (W64 ((r.toNat * 704 : Nat) : Int)) ∧
          sint.Z (W64 ((r.toNat * 704 : Nat) : Int)) ≤ sint.Z dst.len ∧
          sint.Z dst.len ≤ sint.Z dst.cap := by omega
      simp only [hb1, _root_.and_self, ↓reduceIte]
      wp_auto
      have hcap : sint.Z (dst.cap - W64 ((r.toNat * 704 : Nat) : Int)) =
          sint.Z dst.cap - (r.toNat * 704 : Nat) := by
        rw [← hlo']
        word
      have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 704) ∧
          sint.Z (W64 704) ≤ sint.Z (dst.cap - W64 ((r.toNat * 704 : Nat) : Int)) := by
        rw [show sint.Z (W64 704) = 704 from rfl]; omega
      simp only [hb2, _root_.and_self, ↓reduceIte]
      rw [slice_slice _ _ _ _ _ (by omega)]
      rw [show W64 ((r.toNat * 704 : Nat) : Int) + W64 0 =
          W64 ((r.toNat * 704 : Nat) : Int) by simp,
        show W64 ((r.toNat * 704 : Nat) : Int) + W64 704 =
          W64 ((r.toNat * 704 + 704 : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega]
      icases splitLayer dst (ofU8 pre) (bs.drop 2240) r.toNat hr
        (by rw [ofU8, List.length_map]; exact Hinv.2.2.1) hdlen $$ Hht with ⟨Hw, Hjoin⟩
      unfold chunk
      set slot := slice.slice dst w8 (W64 ((r.toNat * 704 : Nat) : Int))
        (W64 ((r.toNat * 704 + 704 : Nat) : Int)) with hslot
      set raw := ((bs.drop 2240).drop (r.toNat * 704)).take 704 with hraw
      have hrawlen : raw.length = 704 := by
        rw [hraw, List.length_take, List.length_drop, List.length_drop, hbs]; omega
      ihave %Hsl := ownSlice_len _ _ _ $$ Hw
      ihave %Hsw := ownSlice_wf _ _ _ $$ Hw
      have hsl : sint.Z slot.len = 704 := by
        have : raw.length = (sint.Z slot.len).toNat := Hsl.1
        omega
      have h560 : sint.Z (W64 560) = 560 := rfl
      have cut (A : List w8) := ownSlice_split_all (GF := GF) (V := w8) (W64 560)
        slot (DFrac.own 1) A ⟨by omega, by omega⟩
      simp only [show sint.nat (W64 560) = 560 from rfl] at cut
      icases (cut raw).1 $$ Hw with ⟨Hw, Hauth⟩
      wp_auto
      have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
          sint.Z (W64 0) ≤ sint.Z slot.cap := by omega
      simp only [hb0, _root_.and_self, ↓reduceIte]
      wp_auto
      have hjr : sint.Z (W64 (uint.Z r)) = (r.toNat : Int) := sint_W64_nat _ (by omega)
      have hbr : 0 ≤ sint.Z (W64 (uint.Z r)) ∧ sint.Z (W64 (uint.Z r)) < 5 := by omega
      have lookT := layerLookup (W64 0) (layerTree tree) 5 r.toNat hr
      have lookL := layerLookup (W32 0) (layerLeaf tree keypair) 5 r.toNat hr
      simp only [hbr, _root_.and_self, ↓reduceIte]
      icases array_acc (V := w64) trees_ptr (sint.Z (W64 (uint.Z r))) _ 5
        (array.mk 5 (layerArray (W64 0) (layerTree tree) 5)) (U r.toNat) hbr.1
        (by rw [hjr]; exact lookT) $$ trees with ⟨Ht, HT⟩
      icases array_acc (V := w32) leaves_ptr (sint.Z (W64 (uint.Z r))) _ 5
        (array.mk 5 (layerArray (W32 0) (layerLeaf tree keypair) 5)) (L r.toNat) hbr.1
        (by rw [hjr]; exact lookL) $$ leaves with ⟨Hl, HL⟩
      wp_auto
      simp only [hbr, _root_.and_self, ↓reduceIte]
      wp_auto
      wp_apply wpWotsTWSignAt marshaledSha256 H HP t pkSeed slot (raw.take 560)
        m_ptr mm (DFrac.own 1) sk skSeed dk r (U r.toNat) (L r.toNat) Hinv.2.1 hsk
        (by simp [hrawlen]) (by omega) $$ [Hr Hw m Hsk] as %_ ⟨Hw, Hr, m, Hsk⟩
      · iframe; iexact Hstart
      -- The final layer uses the cached row, so it needs no worker slots.
      let start := W64 10 + W64 (uint.Z r) * W64 512
      let X := if r.toNat < 4 then
          slice.slice (slice.slice xs node start xs.len) node (W64 0) (W64 512)
        else top
      have hstart : sint.Z start = 10 + (r.toNat : Int) * 512 := by
        unfold start; word
      wp_if_join (fun v => iprop(⌜v = executeVal⌝ ∗ xl_ptr ↦ X ∗
          j_ptr ↦ r ∗ nodes_ptr ↦ xs)) with [xl j nodes]
      · have hj4 : r.toNat < 4 := by simpa [uint.Z] using Hif
        have hx1 : 0 ≤ sint.Z start ∧ sint.Z start ≤ sint.Z xs.len ∧
            sint.Z xs.len ≤ sint.Z xs.cap := by omega
        unfold start at hx1
        simp only [X, hj4, ↓reduceIte, start]
        simp only [hx1, _root_.and_self, ↓reduceIte]
        wp_auto
        have hx2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 512) ∧
            sint.Z (W64 512) ≤ sint.Z (xs.cap - start) := by
          rw [hz, show sint.Z (W64 512) = 512 from rfl]; word
        unfold start at hx2
        simp only [hx2, _root_.and_self, ↓reduceIte]
        wp_auto
        iframe
        ipureintro; rfl
      · have hj4 : ¬ r.toNat < 4 := by simpa [uint.Z] using Hif
        simp only [X, hj4, ↓reduceIte]
        iframe
      iintro %v ⟨%hv, xl, j, nodes⟩
      subst v
      wp_auto
      have hauth : 0 ≤ sint.Z (W64 560) ∧ sint.Z (W64 560) ≤ sint.Z slot.len ∧
          sint.Z slot.len ≤ sint.Z slot.cap := by omega
      simp only [hauth, _root_.and_self, ↓reduceIte]
      wp_auto
      simp only [hbr, _root_.and_self, ↓reduceIte]
      wp_auto
      ihave %Htl := ownSlice_len _ _ _ $$ Htop
      have htl : sint.Z top.len = 512 := by
        have : (topLeaves skSeed pkSeed).length = (sint.Z top.len).toNat := Htl.1
        simp only [topLeaves, nodeRow, List.length_map, List.length_range] at this
        omega
      have hX : sint.Z X.len = 512 := by
        unfold X; split
        · rfl
        · exact htl
      let XM := fun h i => BtcLean.Shrincs.xmssNode skSeed i h pkSeed r.toNat
        (U r.toNat).toNat
      let A := fun h i => BtcLean.Shrincs.Address.xmssTree r.toNat (U r.toNat).toNat h i
      have hn : ∀ h i, (XM h i).length = 16 := fun _ _ => BtcLean.Shrincs.xmssNode_length ..
      have hc : ∀ h i, XM (h + 1) i = BtcLean.Shrincs.hashH pkSeed (A (h + 1) i)
          (XM h (2 * i) ++ XM h (2 * i + 1)) := by
        intro h i
        simp only [XM, A, BtcLean.Shrincs.xmssNode, Nat.shiftLeft_eq, pow_one, Nat.mul_comm]
      have hXM : XM = fun h i =>
          BtcLean.Shrincs.xmssNode skSeed i h pkSeed r.toNat (U r.toNat).toNat := rfl
      clear_value XM
      let Q : IProp GF := iprop(xl_ptr ↦ X ∗ j_ptr ↦ r ∗
        arrayIndexRef w64 (sint.Z (W64 (uint.Z r))) trees_ptr ↦ U r.toNat ∗
        xs ↦* nodeRow count N ∗ top ↦*{dt} topLeaves skSeed pkSeed)
      wp_apply wpAuthPath marshaledSha256 H HS t pkSeed _ (L r.toNat) _ _ 512 (by decide)
        Q XM A hn hc 9 (W32 0) (W32 9) (raw.drop 560) rfl (by simp [W32])
        (by simp [hrawlen])
        $$ [Hr Hauth xl j Ht Hxs Htop] as ⟨Hr, HQ, Hauth⟩
      · unfold Q
        iframe
        isplitr
        · imodintro
          iintro %x %hx %Ψ Hr ⟨xl, j, Ht, Hxs, Htop⟩ HΨ
          wp_auto
          have hxz : sint.Z (W64 (uint.Z x)) = (x.toNat : Int) := sint_W64_nat _ (by omega)
          have hb : 0 ≤ sint.Z (W64 (uint.Z x)) ∧
            sint.Z (W64 (uint.Z x)) < sint.Z X.len := by omega
          simp only [hb, _root_.and_self, ↓reduceIte]
          by_cases h4 : r.toNat < 4
          · have hptr : sliceIndexRef node (sint.Z (W64 (uint.Z x))) X =
                sliceIndexRef node (sint.Z start + x.toNat) xs := by
              simp only [X, h4, ↓reduceIte, slice.slice, sliceIndexRef, hz, add_zero,
                ← go.arrayIndexRef_add, hxz]
            rw [hptr]
            wp_apply wp_load_slice_index (t := node.ty) xs _ _ _
              (array.mk 16 (ofU8 (XM 0 x.toNat))) (by omega) $$ [Hxs] with Hxs
            · iframe
              ipureintro
              set a := (sint.Z start + x.toNat).toNat
              rw [nodeRowLookup _ _ _ (by omega)]
              simp only [N, show ¬a < 10 by omega, ↓reduceIte,
                show (a - 10) % 512 = x.toNat by omega,
                show (a - 10) / 512 = r.toNat by omega, hXM, U]
            iapply HΨ $$ Hr
            iframe
          · have hr4 : r.toNat = 4 := by omega
            simp only [X, h4, ↓reduceIte]
            wp_apply wp_load_slice_index (t := node.ty) top _ _ _
              (array.mk 16 (ofU8 (XM 0 x.toNat))) hb.1 $$ [Htop] with Htop
            · iframe
              ipureintro
              rw [hxz, Int.toNat_natCast, topLeaves, nodeRowLookup _ _ _ hx]
              simp only [hXM, U, hr4, layerTree_top tree ht]
            iapply HΨ $$ Hr
            iframe
        · imodintro
          iintro %h %i %Ψ ⟨xl, j, Ht, Hxs, Htop⟩ HΨ
          wp_auto
          simp only [hbr, _root_.and_self, ↓reduceIte]
          wp_auto
          wp_apply wpXmssTreeAddr K r (U r.toNat) h i
          unfold A
          iapply HΨ
          iframe
      unfold Q
      icases HQ with ⟨-, -, Ht, Hxs, Htop⟩
      ihave leaves := HL $$ %_ Hl
      ihave trees := HT $$ %_ Ht
      have hLt : (L r.toNat).toNat < 512 := layerLeaf_lt tree keypair hk _
      have hshift : (L r.toNat).toNat >>> 9 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      have hlookT : (layerArray (W64 0) (layerTree tree) 5)[r.toNat]? =
        some (U r.toNat) := lookT
      have hlookL : (layerArray (W32 0) (layerLeaf tree keypair) 5)[r.toNat]? =
        some (L r.toNat) := lookL
      rw [hjr, Int.toNat_natCast, set_of_lookup hlookL, set_of_lookup hlookT]
      simp only [authBytes, hshift, ↓reduceIte, List.drop_drop,
        List.drop_of_length_le (show raw.length ≤ 560 + 9 * 16 by omega), List.append_nil]
      let sigj := BtcLean.Shrincs.xmssSign mm skSeed (L r.toNat).toNat pkSeed r.toNat
        (U r.toNat).toNat
      have hsigj : sigj.length = 704 := BtcLean.Shrincs.xmssSign_length ..
      ihave Hslot := (cut (ofU8 sigj)).2 $$ [Hw Hauth]
      · have hW : (ofU8 (BtcLean.Shrincs.wotsTwSign mm skSeed pkSeed r.toNat
            (U r.toNat).toNat (L r.toNat).toNat)).length = 560 := by
          rw [ofU8, List.length_map, BtcLean.Shrincs.wotsTwSign_length]; rfl
        unfold ofU8 at hW
        simp only [sigj, BtcLean.Shrincs.xmssSign, ofU8, List.map_append, hXM,
          BtcLean.Shrincs.sphxXmssHeight]
        rw [List.take_left' hW, List.drop_left' hW]
        iframe
      ihave Hht := Hjoin $$ %(ofU8 sigj) %(by simp [ofU8, hsigj]) Hslot
      wp_for_post
      iframe
      have hr1 : (r + W8 1).toNat = r.toNat + 1 := by
        rw [BitVec.toNat_add, show (W8 1).toNat = 1 from rfl]; omega
      iexists (r + W8 1), XM 9 0, pre ++ sigj
      rw [hr1, show ofU8 (pre ++ sigj) = ofU8 pre ++ ofU8 sigj by simp [ofU8]]
      iframe
      ipureintro
      refine ⟨by omega, hn _ _, by rw [List.length_append, hsigj]; omega, ?_⟩
      rw [Hinv.2.2.2, show 5 - r.toNat = (4 - r.toNat) + 1 by omega,
        show 5 - (r.toNat + 1) = 4 - r.toNat by omega, List.append_assoc]
      simp only [BtcLean.Shrincs.hypertreeSignLoop,
        BtcLean.Shrincs.xmssPubkeyFromSig_xmssSign,
        BtcLean.Shrincs.sphxXmssHeight, sigj, hXM, hshift]
      simp only [U, L, layerTree_succ, layerLeaf_succ]
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hr : r.toNat = 5 := by
      have : ¬ r.toNat < 5 := by simpa [uint.Z] using hlt
      omega
    have he : Y = pre := by
      rw [Hinv.2.2.2, hr, show 5 - 5 = 0 from rfl,
        BtcLean.Shrincs.hypertreeSignLoop, List.append_nil]
    rw [hr, List.drop_of_length_le (show (bs.drop 2240).length ≤ 5 * 704 by simp [hbs]),
      List.append_nil, ← he]
    iapply HΦ
    iframe Hpk Hsk Hd Htop
    let fsig := BtcLean.Shrincs.forsSign dg skSeed pkSeed 0 tree.toNat keypair.toNat
    have hf : ofU8 fsig = ((List.range 10).map C).flatten := by
      simp only [fsig, BtcLean.Shrincs.forsSign, BtcLean.Shrincs.concat, List.map_flatten,
        List.map_map, C, ofU8, hD, BtcLean.Shrincs.sphxForsCount,
        BtcLean.Shrincs.sphxForsHeight, Function.comp_def]
    have hflen : ((List.range 10).map C).flatten.length = 2240 := by
      rw [← hf, ofU8, List.length_map, BtcLean.Shrincs.forsSign_length]; rfl
    have heq : ofU8 (sphxSignature dg skSeed pkSeed tree.toNat keypair.toNat) =
        ((List.range 10).map C).flatten ++ ofU8 Y := by
      rw [sphxSignature]
      rw [BtcLean.Shrincs.forsPubkeyFromSig_forsSign, ← hf, hY]
      simp only [ofU8, List.map_append, msg, hT]
      rfl
    rw [heq]
    iapply (sp _).2
    rw [List.take_left' hflen, List.drop_left' hflen]
    rw [hfs, hdst]
    isplitl [Hfs]
    · iexact Hfs
    iexact Hht

end ShrincsGo
end Perennial
