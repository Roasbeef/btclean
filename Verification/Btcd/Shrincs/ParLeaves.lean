import Shrincs.WorkerSlots
import Shrincs.WorkerShares
import Shrincs.NewHasher
import Shrincs.WorkerPool

/-!
  # Parallel generation of leaf rows

  The small-pool case writes the row in order. With several workers
  each job owns exactly one output slot and the input of that callback.

  Checked claims:
  * `wpParLeaves` verifies both branches of the translated worker pool.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo
open sync.join
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
private theorem remainingWorkers (R : Nat → IProp GF) (n k : Nat) (hk : k < n) :
    iprop([∗list] i ∈ (List.range n).drop k, R i) ⊣⊢
      iprop(R k ∗ ([∗list] i ∈ (List.range n).drop (k+1), R i)) := by
  rw [List.drop_eq_getElem_cons (by simpa using hk : k < (List.range n).length), List.getElem_range]
  exact BigSepL.bigSepL_cons

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
private theorem returnedWorkers (S : Nat → IProp GF) (k : Nat) :
    iprop([∗list] i ∈ List.range (k+1), S i) ⊣⊢
      iprop(([∗list] i ∈ List.range k, S i) ∗ S k) := by
  rw [List.range_succ]
  exact BigSepL.bigSepL_snoc

private theorem wpMinWorkers (a b : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [go.int, go.int])) (Val #a)) (Val #b))
    {{ RET #(if sint.Z a < sint.Z b then a else b); True }} := by
  iintro %Φ _ HΦ
  wp_func_call
  wp_call
  by_cases h : sint.Z a < sint.Z b
  · rw [_root_.decide_eq_true h, ite_eq_left h]
    wp_auto
    iapply HΦ $$ %trivial
  rw [_root_.decide_eq_false h, ite_eq_right h]
  wp_auto
  iapply HΦ $$ %trivial

/-- The scheduler reports a number of processors that fits in the
WaitGroup counter when called with zero. -/
def MaxProcsContract : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! runtime.GOMAXPROCS)) (Val #(W64 0)))
  {{ (n : w64), RET #n; ⌜0 < sint.Z n ∧ sint.Z n < 2 ^ 31⌝ }}

-- The linter cannot see the name that `irename` gives the inaccessible Iris range counter.
set_option linter.unusedTactic false in
set_option maxHeartbeats 3500000 in
-- The proof checks both serial and concurrent loops, including the goroutine body.
/-- The worker pool returns the requested row and all callback results. -/
theorem wpParLeaves [sync.Assumptions] (H : HasherHyps (GF := GF) marshaledSha256)
    (M : Sha256MarshalCode) (MP : MaxProcsContract (GF := GF)) :
    ParLeavesContract (GF := GF) marshaledSha256 := by
  intro pk pkSeed dk count m leaf R S N hc hpk hm
  have K := H.code
  have := K.node_type; have := K.hasher_type; have := K.parLeaves_unfold
  iintro %Φ ⟨#Hpkg, Hpk, HR, #Hleaf⟩ HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_slice_make2 (V := node) (st := node.ty.SliceType) (t := node.ty) count
    $$ [] as %xs ⟨Hxs, Hcap⟩
  · ipureintro; omega
  rw [show sint.nat count = m by simp only [sint.nat, hc]; omega]
  ihave %Hl := ownSlice_len _ _ _ $$ Hxs
  have hl : sint.Z xs.len = (m : Int) := by
    have : (List.replicate m (zero_val node)).length = (sint.Z xs.len).toNat := Hl.1
    rw [List.length_replicate] at this
    omega
  unfold MaxProcsContract at MP
  wp_apply MP as %p %hp
  wp_apply wpMinWorkers p count
  set w := if sint.Z p < sint.Z count then p else count with hw
  have hw' : 0 ≤ sint.Z w ∧ sint.Z w ≤ m ∧ sint.Z w < 2 ^ 31 := by
    rw [hw]; split <;> omega
  let I := fun (i : Nat) => iprop(R i ∗ sliceIndexRef node i xs ↦ zero_val node)
  let O := fun (i : Nat) => iprop(S i ∗
    sliceIndexRef node i xs ↦ (array.mk 16 (ofU8 (N i)) : node))
  icases workerSlots xs m N $$ Hxs with ⟨Hw, Hjoin⟩
  ihave HI : iprop([∗list] i ∈ List.range m, I i) $$ [HR Hw]
  · unfold I
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe
  ihave Hfinish : iprop(([∗list] i ∈ List.range m, O i) -∗
      ([∗list] i ∈ List.range m, S i) ∗ xs ↦* nodeRow m N) $$ [Hjoin]
  · iintro HO
    unfold O
    icases BigSepL.bigSepL_sep_eqv.1 $$ HO with ⟨HS, Hw⟩
    iframe
    iapply Hjoin $$ Hw
  wp_if_destruct
  · wp_apply wpNewHasher K H.sha H.generic M pk pkSeed dk $$ [Hpk] as %t ⟨Hpk, Hr⟩
    · iframe
    rename_i ikey_ptr
    irename : (ikey_ptr ↦ zero_val w64 : IProp GF) => ikey
    ihave IH : iprop(∃ (k kk : w64),
        "i" ∷ i_ptr ↦ k ∗ "ikey" ∷ ikey_ptr ↦ kk ∗
        "Hr" ∷ hasherRep marshaledSha256 t pkSeed ∗
        "HI" ∷ ([∗list] i ∈ (List.range m).drop (sint.Z k).toNat, I i) ∗
        "HO" ∷ ([∗list] i ∈ List.range (sint.Z k).toNat, O i) ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ m⌝) $$ [i ikey HI Hr]
    · iexists _, _
      iframe
      rw [show (sint.Z (W64 0)).toNat = 0 from rfl, List.drop_zero]
      iframe
      isplitl []
      · rw [List.range_zero]; iapply BigSepL.bigSepL_nil.2; iempintro
      ipureintro; rw [show sint.Z (W64 0) = 0 from rfl]; omega
    wp_for IH
    by_cases hlt : sint.Z k < sint.Z xs.len
    · have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z xs.len := ⟨Hk.1, hlt⟩
      set a := (sint.Z k).toNat with ha
      have ham : a < m := by omega
      icases (remainingWorkers I m a ham).1 $$ HI with ⟨⟨HR, Hw⟩, HI⟩
      simp only [hlt, _root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [hb, _root_.and_self, ↓reduceIte]
      have he : sint.Z k = (a : Int) := by omega
      rw [he]
      wp_auto
      wp_bind (App (App (Val #leaf) (Val #t)) (Val #k))
      iapply Hleaf $$ %t %k %(by omega) Hr HR
      iintro Hr HS
      wp_auto
      simp only [hb, _root_.and_self, ↓reduceIte]
      rw [he]
      wp_auto
      wp_for_post
      iframe
      iexists (k + W64 1), k
      have hstep : sint.Z (k + W64 1) = sint.Z k + 1 := by word
      rw [show (sint.Z (k + W64 1)).toNat = a + 1 by omega]
      iframe
      isplitr []
      · iapply (returnedWorkers O a).2; iframe
        unfold O; simp only [Int.toNat_natCast]; iframe
      ipureintro; omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [show (sint.Z k).toNat = m by omega]
    icases Hfinish $$ HO with ⟨HS, Hxs⟩
    iapply HΦ
    iframe
  have h1 : sint.Z (W64 1) = 1 := rfl
  set n := (sint.Z w).toNat with hn
  have hn0 : 0 < n := by omega
  have hn31 : n < 2 ^ 31 := by omega
  have HS : sha256Pkg (GF := GF) ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync ∗
      isPkgInit (PROP := IProp GF) pkg_id.sync.atomic := by
    iintro _
    simp only [isPkgInit_unfold, IsPkgInit.isPkgInitDeps, IsPkgInit.isPkgInitDef, named]
    repeat first | isplit | imodintro | itrivial
  icases HS $$ Hpkg with ⟨#Hsync, #Hatomic⟩
  imod sync.init_WaitGroup (wgjN.@"wg") wg_ptr $$ wg with ⟨%γ, Hwg⟩
  imod sync.join.init wg_ptr γ $$ Hwg with Hwg
  imod WorkerPool.start next_ptr m n I O hm hn0 hn31 $$ [next HI]
    with ⟨%token, %done, Ht, Hdone, #Hadd⟩
  · iframe
  let F : DFrac → IProp GF := fun d => iprop(pkSeed_ptr ↦{d} pk ∗
    count_ptr ↦{d} count ∗ leaf_ptr ↦{d} leaf ∗ out_ptr ↦{d} xs)
  let G : DFrac → IProp GF := fun d => iprop(pk ↦{d} (array.mk 16 (ofU8 pkSeed) : node))
  obtain ⟨u, hu⟩ := splitWorkers F n hn0 (DFrac.own 1)
  obtain ⟨v, hv⟩ := splitWorkers G n hn0 dk
  ihave Hptr := hu.1 $$ [pkSeed count leaf out]
  · unfold F; iframe
  ihave Hpk := hv.1 $$ Hpk
  let A := fun (a : IProp GF) i => iprop(F (u i) ∗ G (v i) ∗ a)
  let B := fun a k => iprop([∗list] i ∈ List.range k, A a i)
  have he (a : IProp GF) : B a n ⊣⊢
      iprop(([∗list] i ∈ List.range n, F (u i)) ∗ ([∗list] i ∈ List.range n, G (v i)) ∗
        ([∗list] _i ∈ List.range n, a)) := by
    refine BigSepL.bigSepL_sep_eqv.trans (sep_congr .rfl ?_)
    exact BigSepL.bigSepL_sep_eqv
  ihave HA := (he token).2 $$ [Hptr Hpk Ht]
  · iframe
  ihave Hwg := ownAdder_wand (B done 0) wg_ptr _ _ $$ [] Hwg
  · iintro -
    unfold B
    rw [List.range_zero]
    iapply BigSepL.bigSepL_nil.2; iempintro
  ihave IH : iprop(∃ (k : w64),
      "ri" ∷ «$range_i_ptr» ↦ k ∗
      "Hwg" ∷ ownAdder wg_ptr (W32 (sint.Z k)) (B done (sint.Z k).toNat) ∗
      "HA" ∷ ([∗list] i ∈ (List.range n).drop (sint.Z k).toNat, A token i) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ n⌝) $$ [«$range_i» Hwg HA]
  · iexists (zero_val w64)
    rw [show sint.Z (zero_val w64) = 0 from rfl, Int.toNat_zero, List.drop_zero]
    unfold B
    iframe
    ipureintro; omega
  wp_for IH
  wp_if_destruct
  · set a := (sint.Z k).toNat with ha
    have han : a < n := by omega
    icases (remainingWorkers (A token) n a han).1 $$ HA with ⟨Ha, HA⟩
    have hw32 : sint.Z (W32 (sint.Z k)) = sint.Z k := by word
    wp_apply wpWaitGroupGo wg_ptr (W32 (sint.Z k)) (B done a) (A done a) _ (by omega)
      $$ [Hwg Ha] as Hwg
    · iframe
      unfold A F G
      icases Ha with ⟨⟨pkSeed, count, leaf, out⟩, Hpk, Ht⟩
      wp_auto
      wp_apply wpNewHasher K H.sha H.generic M pk pkSeed (v a) $$ [Hpk] as %t ⟨Hpk, Hr⟩
      · iframe
      ihave JH : iprop("Ht" ∷ token ∗ "Hr" ∷ hasherRep marshaledSha256 t pkSeed)
        $$ [Ht Hr]
      · iframe
      wp_for JH
      wp_bind (App (Val (next_ptr @!! go.GoType.PointerType sync.atomic.Int64.ty @!! go!"Add"))
        (Val #(W64 1)))
      iapply Hadd $$ Hatomic Ht
      iintro %x %hx Hjob
      wp_auto
      wp_if_destruct
      · have hj : ¬ sint.Z (x - W64 1) < m := by omega
        rw [ite_eq_right hj]
        wp_for_post
        iframe
        ipureintro; rfl
      have hj : sint.Z (x - W64 1) < m := by omega
      rw [ite_eq_left hj]
      icases Hjob with ⟨⟨HR, Hslot⟩, Hput⟩
      wp_bind (App (App (Val #leaf) (Val #t)) (Val #(x - W64 1)))
      iapply Hleaf $$ %t %(x - W64 1) %(And.intro hx hj) Hr HR
      iintro Hr HS
      wp_auto
      have hb : 0 ≤ sint.Z (x - W64 1) ∧ sint.Z (x - W64 1) < sint.Z xs.len := by omega
      simp only [hb, _root_.and_self, ↓reduceIte]
      rw [Int.toNat_of_nonneg hx]
      wp_auto
      ihave Ht := Hput $$ [HS Hslot]
      · unfold O; rw [Int.toNat_of_nonneg hx]; iframe
      wp_for_post
      iframe
      isplitl [Ht]
      · iexact Ht
      iexact Hr
    ihave Hwg := ownAdder_wand (B done (a+1)) wg_ptr _ _ $$ [] Hwg
    · iintro H
      iapply (returnedWorkers (A done) a).2
      iexact H
    wp_for_post
    iframe
    iexists (k + W64 1)
    have hstep : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    rw [show (sint.Z (k + W64 1)).toNat = a + 1 by omega,
      show W32 (sint.Z (k + W64 1)) = W32 (sint.Z k) + W32 1 by word]
    iframe
    ipureintro; omega
  rw [show (sint.Z k).toNat = n by omega]
  let result := iprop(F (DFrac.own 1) ∗ G dk ∗ ▷ ([∗list] i ∈ List.range m, O i))
  ihave Hwg := ownAdder_wand result wg_ptr _ _ $$ [Hdone] Hwg
  · iintro HB
    icases (he done).1 $$ HB with ⟨Hp0, Hp, Hd⟩
    ihave Hptr := hu.2 $$ Hp0
    ihave Hpk := hv.2 $$ Hp
    ihave HO := Hdone $$ Hd
    unfold result; iframe
  wp_bind (App (Val (wg_ptr @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Wait"))
    (Val #()))
  iapply sync.join.WaitGroup.wp_Wait result _ _ $$ [Hwg]
  · iframe; iexact Hsync
  inext
  iintro ⟨HB, -⟩
  unfold result F
  wp_pure
  icases HB with ⟨⟨-, -, -, out⟩, Hpk, HO⟩
  wp_auto
  icases Hfinish $$ HO with ⟨HS, Hxs⟩
  iapply HΦ
  unfold G
  iframe

end ShrincsGo
end Perennial
