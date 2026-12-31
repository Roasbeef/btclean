import Shrincs.WaitGroup
import Shrincs.SliceFacts

/-!
  # The atomic counter in the SHRINCS worker pool

  The counter allocates jobs in increasing index order. Workers finish in
  any order. Each fetch deposits the previous job's result, then either
  assigns a fresh job or retires the worker. The last retiring worker can
  recover the complete row because every job has returned its fragment.

  Checked claims:
  * `start` splits the jobs between workers and recovers their outputs.
-/

namespace Perennial.ShrincsGo.WorkerPool
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable {GF : BundledGFunctors}

private noncomputable def row (O : Nat → IProp GF) : Nat → IProp GF
  | 0 => iprop(True)
  | n + 1 => iprop(row O n ∗ O n)

private theorem rowOut (O : Nat → IProp GF) (m : Nat) :
    row O m ⊢ [∗list] i ∈ List.range m, O i := by
  induction m with
  | zero => exact BigSepL.bigSepL_nil_intro
  | succ m ih =>
    rw [row, List.range_succ]
    iintro ⟨Hr, Ho⟩
    iapply BigSepL.bigSepL_snoc.2
    ihave Hr := ih $$ Hr
    iframe

section accounting
variable [AllG GF]

private theorem issue (g : GName) (w : Nat) :
    ownToks (GF := GF) g w ⊢ [∗list] _i ∈ List.range w, ownToks g 1 := by
  induction w with
  | zero => exact BigSepL.bigSepL_nil_intro
  | succ w ih =>
    rw [List.range_succ]
    iintro H
    icases (ownToks_add 1 w g).1 $$ H with ⟨Hw, H1⟩
    ihave Hw := ih $$ Hw
    iapply BigSepL.bigSepL_snoc.2
    iframe

private theorem collect (g : GName) (w : Nat) (Q : IProp GF) (hw : 0 < w) :
    iprop([∗list] _i ∈ List.range w, ownToks g 1 ∨ Q) ⊢ ownToks g w ∨ Q := by
  induction w, hw using Nat.le_induction with
  | base =>
    rw [show List.range 1 = [0] from rfl]
    exact (BigSepL.bigSepL_singleton (Φ := fun _ (_ : Nat) => iprop(ownToks g 1 ∨ Q))).1
  | succ w hw ih =>
    rw [List.range_succ]
    iintro H
    icases BigSepL.bigSepL_snoc.1 $$ H with ⟨Hw, H1⟩
    icases H1 with (H1 | HQ)
    · icases ih $$ Hw with (Hw | HQ)
      · ileft
        iapply (ownToks_add 1 w g).2
        iframe
      · iright; iexact HQ
    · iright; iexact HQ

private noncomputable def token (β γ : GName) (O : Nat → IProp GF) : IProp GF :=
  iprop(ownToks β 1 ∨ ∃ i, ownAprop γ (O i) ∗ O i)

private noncomputable def retired (δ : GName) (m : Nat) (O : Nat → IProp GF) : IProp GF :=
  iprop(ownToks δ 1 ∨ ▷ row O m)

private theorem allReturned (δ : GName) (m w : Nat) (O : Nat → IProp GF) (hw : 0 < w) :
    ⊢ ownTokAuth δ (w - 1) -∗ ([∗list] _j ∈ List.range w, retired δ m O) -∗
      ▷ ([∗list] i ∈ List.range m, O i) := by
  iintro Hauth H
  unfold retired
  icases collect δ w iprop(▷ row O m) hw $$ H with (Ht | HQ)
  · icombine Hauth Ht gives %h
    omega
  · inext; iapply rowOut; iexact HQ

/-- At count `k` the first `min k m` jobs have been issued. Of the `k`
worker tokens collected by fetches, `n` have been returned on deposit. -/
private noncomputable def book (β γ : GName) (m w k : Nat) (O : Nat → IProp GF) : IProp GF :=
  iprop(∃ (n : Nat) (P : IProp GF), ⌜n ≤ min k m⌝ ∗
    ownTokAuth β w ∗ ownToks β (k - n) ∗
    ownApropAuth γ (row O (min k m)) (min k m) ∗ ownApropFrag γ P n ∗
    (if k < m + w then P else True))

private theorem deposit (β γ : GName) (m w k : Nat) (O : Nat → IProp GF) :
    ⊢ book β γ m w k O -∗ token β γ O -∗
      ∃ (n : Nat) (P : IProp GF), ⌜n ≤ min k m ∧ k - n < w⌝ ∗
        ownTokAuth β w ∗ ownToks β (k + 1 - n) ∗
        ownApropAuth γ (row O (min k m)) (min k m) ∗ ownApropFrag γ P n ∗ P := by
  unfold book token
  iintro ⟨%n, %P, %hn, Ha, Ht, Hout, Hf, HP⟩ H
  icases H with (H1 | ⟨%i, H1, HO⟩)
  · icombine Ht H1 as Ht
    icombine Ha Ht gives %ht
    rw [ite_eq_left (by omega : k < m + w), show k - n + 1 = k + 1 - n by omega]
    iexists n, P
    iframe
    ipureintro; omega
  · icombine Hf H1 as Hf
    icombine Hout Hf gives %hn'
    icombine Ha Ht gives %ht
    rw [ite_eq_left (by omega : k < m + w)]
    iexists (n + 1), iprop(P ∗ O i)
    rw [show k + 1 - (n + 1) = k - n by omega]
    iframe
    ipureintro; omega


private noncomputable def shared (β γ δ : GName) (m w k : Nat) (I O : Nat → IProp GF) :
    IProp GF :=
  iprop(book β γ m w k O ∗ ownToks δ (w - 1 - (k - m)) ∗
    ([∗list] i ∈ (List.range m).drop k, I i))

private theorem advance (β γ δ : GName) (m w k : Nat) (I O : Nat → IProp GF) (hw : 0 < w) :
    ⊢ shared β γ δ m w k I O -∗ token β γ O ==∗
      ⌜k < m + w⌝ ∗ shared β γ δ m w (k + 1) I O ∗
      (if k < m then I k ∗ (O k -∗ token β γ O) else retired δ m O) := by
  unfold shared
  iintro ⟨Hbook, Hδ, HI⟩ Htok
  icases deposit β γ m w k O $$ Hbook Htok with ⟨%n, %P, %hn, Ha, Ht, Hout, Hf, HP⟩
  have hkw : k < m + w := by omega
  by_cases h : k < m
  · rw [Nat.min_eq_left (by omega : k ≤ m), ite_eq_left h]
    imod ownApropAuth_add (O k) γ _ _ $$ Hout with ⟨Hout, Hjob⟩
    have he : (List.range m).drop k = k :: (List.range m).drop (k+1) := by
      rw [List.drop_eq_getElem_cons (show k < (List.range m).length by simpa), List.getElem_range]
    rw [he]
    icases HI with ⟨Hk, HI⟩
    imodintro
    isplitr
    · ipureintro; exact hkw
    isplitr [Hk Hjob]
    · unfold book
      simp only [Nat.min_eq_left (by omega : k + 1 ≤ m), row,
        ite_eq_left (by omega : k + 1 < m + w),
        show k + 1 - m = k - m by omega]
      isplitr [Hδ HI]
      swap
      · iframe
      iexists n, P
      iframe
      ipureintro; omega
    iframe
    iintro HO
    unfold token
    iright; iexists k; iframe
  · rw [Nat.min_eq_right (by omega : m ≤ k), ite_eq_right h]
    have hd : (List.range m).drop (k + 1) = (List.range m).drop k := by
      rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
    rw [hd]
    imodintro
    isplitr
    · ipureintro; exact hkw
    unfold retired book
    rw [Nat.min_eq_right (by omega : m ≤ k + 1)]
    by_cases hr : k + 1 < m + w
    · simp only [ite_eq_left hr, show w - 1 - (k - m) = (w - 1 - (k + 1 - m)) + 1 by omega]
      icases (ownToks_add 1 _ _).1 $$ Hδ with ⟨Hδ, H1⟩
      isplitr [H1]
      · isplitr [Hδ HI]
        swap
        · iframe
        iexists n, P
        iframe
        ipureintro; omega
      ileft; iexact H1
    · have he : n = m := by omega
      subst n
      icombine Hf Hout gives #Hagree
      simp only [ite_eq_right hr, show w - 1 - (k + 1 - m) = w - 1 - (k - m) by omega]
      isplitr [HP]
      · iframe Hδ HI
        iexists m, P
        iframe
        ipureintro; omega
      iright
      icases Hagree with ⟨Himp, -⟩
      iapply Himp
      inext; iexact HP

end accounting


section counter
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [sync.Assumptions]

private noncomputable def poolInv (next : Loc) (β γ δ : GName) (m w : Nat)
    (I O : Nat → IProp GF) : IProp GF :=
  iprop(∃ k : Nat, sync.atomic.ownInt64 next (DFrac.own 1) (W64 (k : Int)) ∗
    shared β γ δ m w k I O)

/-- Each fetch either hands out a unique index with its inputs or retires a
worker. Once all workers retire, their results reconstruct the output row. -/
theorem start (next : Loc) (m w : Nat) (I O : Nat → IProp GF)
    (hm : m ≤ 2 ^ 32) (hw : 0 < w) (hw' : w < 2 ^ 31) :
    (next ↦ (zero_val sync.atomic.Int64) ∗ ([∗list] i ∈ List.range m, I i) : IProp GF) ⊢
      |={⊤}=> ∃ token done : IProp GF,
        ([∗list] _j ∈ List.range w, token) ∗
        (([∗list] _j ∈ List.range w, done) -∗ ▷ ([∗list] i ∈ List.range m, O i)) ∗
        (□ ∀ Φ : val → IProp GF, isPkgInit (PROP := IProp GF) pkg_id.sync.atomic -∗ token -∗
          (∀ x : w64, ⌜0 ≤ sint.Z (x - W64 1)⌝ -∗
            (if sint.Z (x - W64 1) < m then
               I (sint.Z (x - W64 1)).toNat ∗ (O (sint.Z (x - W64 1)).toNat -∗ token)
             else done) -∗ Φ #x) -∗
          WP (App (Val (next @!! go.GoType.PointerType sync.atomic.Int64.ty @!! go!"Add"))
            (Val #(W64 1))) {{ Φ }})
    := by
  iintro ⟨Hnext, HI⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%β, Hβ⟩
  imod ownTokAuth_add w β 0 $$ Hβ with ⟨Hβ, Hw⟩
  imod ownToks_0 (GF := GF) β with H0
  imod ownTokAuth_alloc (GF := GF) with ⟨%δ, Hδ⟩
  imod ownTokAuth_add (w - 1) δ 0 $$ Hδ with ⟨Hδ, Hremaining⟩
  imod ownApropAuth_alloc (GF := GF) with ⟨%γ, Hγ⟩
  ihave Hfrag := ownApropFrag_0 (GF := GF) γ
  simp only [Nat.zero_add]
  imod inv_alloc (nroot.@"shrincsPool") ⊤ (poolInv next β γ δ m w I O)
    $$ [Hnext HI Hβ H0 Hremaining Hγ Hfrag] with #Hinv
  · inext
    unfold poolInv
    iexists 0
    rw [sync.atomic.ownInt64_unseal]
    unfold sync.atomic.ownInt64Def shared
    isplitl [Hnext]
    · rw [show (zero_val sync.atomic.Int64) =
        ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := W64 (0 : Nat) } : sync.atomic.Int64)
          from rfl]
      iexact Hnext
    simp only [Nat.zero_sub, Nat.sub_zero, List.drop_zero]
    isplitr [HI Hremaining]
    swap
    · iframe
    unfold book
    iexists 0, iprop(True)
    simp only [Nat.zero_min, Nat.sub_zero, row, show 0 < m + w by omega, ↓reduceIte]
    iframe
    iframe Hfrag
    ipureintro; omega
  imodintro
  iexists token β γ O, retired δ m O
  isplitl [Hw]
  · ihave Hw := issue β w $$ Hw
    iapply BigSepL.bigSepL_mono_of_forall (Φ := fun _ _ => ownToks β 1) _ $$ Hw
    iintro %_ %_ H; unfold token; ileft; iexact H
  isplitl [Hδ]
  · iapply allReturned δ m w O hw $$ Hδ
  imodintro
  iintro %Φ #Hinit Htok HΦ
  iapply sync.atomic.Int64.wp_Add next (W64 1) $$ Hinit
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold poolInv
  icases Hi with ⟨%k, Hnext, Hshared⟩
  iexists (W64 (k : Int))
  iframe Hnext
  iintro Hnext
  imod Hmask with _
  imod advance β γ δ m w k I O hw $$ Hshared Htok with ⟨%hk, Hshared, Hres⟩
  have hword : (W64 (k : Int) + W64 1 : w64) = W64 ((k + 1 : Nat) : Int) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (BitVec.ofInt_add ..).symm
  imod Hclose $$ [Hnext Hshared] with _
  · inext
    iexists k + 1
    rw [hword]
    iframe
  imodintro
  iapply HΦ $$ [] [Hres]
  · rw [add_sub_cancel_right, sint_W64_nat k (by omega)]
    ipureintro; omega
  rw [add_sub_cancel_right, sint_W64_nat k (by omega)]
  simp only [Int.ofNat_lt, Int.toNat_natCast]
  iexact Hres

end counter

end Perennial.ShrincsGo.WorkerPool
