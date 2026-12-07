import Shrincs.HasherRep
import Shrincs.Address

/-!
  # WOTS chain iteration

  `(*hasher).wotsTWChain(x, start, stop, …)` and
  `(*hasher).wotsCChain(x, start, stop, …)` apply `f` under the chain's hash
  address for each step `j` with `start ≤ j < stop`, counting `j` in a
  `uint32`. This module proves they compute the spec's `wotsTwChainIter` and
  `wotsCChainIter`. When `start ≥ stop` the Go loop runs no step and the
  spec's `stop - start` is zero, so the two agree there too; and `j + 1`
  cannot wrap, since `j < stop` is a `uint32`.

  Checked claims:
  - `chainSteps_succ`: one more chain step applies `step` at `start + k`.
  - `wpWotsTWChain`: `wotsTWChain` returns `wotsTwChainIter`.
  - `wpWotsCChain`: `wotsCChain` returns `wotsCChainIter`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Running `k + 1` chain steps from `start` is running `k` steps and then
applying `step` at `start + k`. -/
theorem chainSteps_succ (step : Nat → List UInt8 → List UInt8) (x : List UInt8)
    (start k : Nat) :
    BtcLean.Shrincs.chainSteps step x start (k + 1) =
      step (start + k) (BtcLean.Shrincs.chainSteps step x start k) := by
  rw [BtcLean.Shrincs.chainSteps_add]
  rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`wotsTWChain` is the spec's WOTS-TW chain.** On a hasher keyed to
`pkSeed`, `t.wotsTWChain(x, start, stop, layer, tree, keypair, chain)` for a
16-byte node `x` returns `wotsTwChainIter x start stop pkSeed layer tree
keypair chain`, and gives the hasher back. -/
theorem wpWotsTWChain (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (x : List UInt8) (start stop : w32) (layer : w8) (tree : w64) (keypair chain : w32)
    (hx : x.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed : IProp GF) }}
      (App (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWChain"))
        (Val #(array.mk 16 (ofU8 x) : GoArray w8 16))) (Val #start)) (Val #stop))
        (Val #layer)) (Val #tree)) (Val #keypair)) (Val #chain))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsTwChainIter x start.toNat stop.toNat
          pkSeed layer.toNat tree.toNat keypair.toNat chain.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  set step : Nat → List UInt8 → List UInt8 := fun j n =>
    BtcLean.Shrincs.hashF pkSeed (.wotsTwHash layer.toNat tree.toNat keypair.toNat chain.toNat j) n
    with hstep
  have hlen : ∀ k, (BtcLean.Shrincs.chainSteps step x start.toNat k).length = 16 := fun k =>
    BtcLean.Shrincs.chainSteps_length _ (fun _ _ _ => BtcLean.Shrincs.hashF_length ..) x hx _ _
  ihave IH : iprop(∃ (j : w32),
      "j" ∷ j_ptr ↦ j ∗
      "x" ∷ x_ptr ↦ (array.mk 16 (ofU8 (BtcLean.Shrincs.chainSteps step x start.toNat
        (j.toNat - start.toNat))) : GoArray w8 16) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "%Hj" ∷ ⌜start.toNat ≤ j.toNat ∧ (j.toNat ≤ stop.toNat ∨ j = start)⌝) $$ [j x Hr]
  · iexists start
    iframe
    simp only [Nat.sub_self]
    iframe
    ipureintro; exact ⟨le_refl _, Or.inr trivial⟩
  wp_for IH
  by_cases hlt : uint.Z j < uint.Z stop
  · have hjs : j.toNat < stop.toNat := by simpa [uint.Z] using hlt
    simp only [hlt, decide_true, ↓reduceIte]
    wp_auto
    wp_apply wpWotsTWHashAddr K layer tree keypair chain j
    wp_apply wpFRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) x_ptr _ (DFrac.own 1) (hlen _)
      $$ [Hr adrs x] as ⟨Hr, Ha, Hx⟩
    · iframe
    wp_auto
    wp_for_post
    have hj1 : (j + W32 1).toNat = j.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]
      have := stop.isLt
      omega
    have hsub : (j + W32 1).toNat - start.toNat = (j.toNat - start.toNat) + 1 := by omega
    iframe
    iexists (j + W32 1)
    iframe
    rw [hsub, chainSteps_succ, show start.toNat + (j.toNat - start.toNat) = j.toNat by omega]
    iframe
    ipureintro; omega
  have hjs : stop.toNat ≤ j.toNat := by simpa [uint.Z] using hlt
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hfin : j.toNat - start.toNat = stop.toNat - start.toNat := by
    rcases Hj with ⟨h1, h2 | h2⟩
    · omega
    · subst h2; omega
  rw [hfin, show BtcLean.Shrincs.chainSteps step x start.toNat (stop.toNat - start.toNat) =
    BtcLean.Shrincs.wotsTwChainIter x start.toNat stop.toNat pkSeed layer.toNat tree.toNat
      keypair.toNat chain.toNat from rfl]
  iapply HΦ $$ Hr

/-- **`wotsCChain` is the spec's WOTS+C chain.** On a hasher keyed to
`pkSeed`, `t.wotsCChain(x, start, stop, height, index, chain)` for a
16-byte node `x` returns `wotsCChainIter x start stop pkSeed height index
chain`, and gives the hasher back. -/
theorem wpWotsCChain (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (x : List UInt8) (start stop : w32) (height : w8) (index : w64) (chain : w32)
    (hx : x.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCChain"))
        (Val #(array.mk 16 (ofU8 x) : GoArray w8 16))) (Val #start)) (Val #stop))
        (Val #height)) (Val #index)) (Val #chain))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsCChainIter x start.toNat stop.toNat
          pkSeed height.toNat index.toNat chain.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  set step : Nat → List UInt8 → List UInt8 := fun j n =>
    BtcLean.Shrincs.hashF pkSeed (.wotsCHash height.toNat index.toNat chain.toNat j) n
    with hstep
  have hlen : ∀ k, (BtcLean.Shrincs.chainSteps step x start.toNat k).length = 16 := fun k =>
    BtcLean.Shrincs.chainSteps_length _ (fun _ _ _ => BtcLean.Shrincs.hashF_length ..) x hx _ _
  ihave IH : iprop(∃ (j : w32),
      "j" ∷ j_ptr ↦ j ∗
      "x" ∷ x_ptr ↦ (array.mk 16 (ofU8 (BtcLean.Shrincs.chainSteps step x start.toNat
        (j.toNat - start.toNat))) : GoArray w8 16) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "%Hj" ∷ ⌜start.toNat ≤ j.toNat ∧ (j.toNat ≤ stop.toNat ∨ j = start)⌝) $$ [j x Hr]
  · iexists start
    iframe
    simp only [Nat.sub_self]
    iframe
    ipureintro; exact ⟨le_refl _, Or.inr trivial⟩
  wp_for IH
  by_cases hlt : uint.Z j < uint.Z stop
  · have hjs : j.toNat < stop.toNat := by simpa [uint.Z] using hlt
    simp only [hlt, decide_true, ↓reduceIte]
    wp_auto
    wp_apply wpWotsCHashAddr K height index chain j
    wp_apply wpFRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) x_ptr _ (DFrac.own 1) (hlen _)
      $$ [Hr adrs x] as ⟨Hr, Ha, Hx⟩
    · iframe
    wp_auto
    wp_for_post
    have hj1 : (j + W32 1).toNat = j.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]
      have := stop.isLt
      omega
    have hsub : (j + W32 1).toNat - start.toNat = (j.toNat - start.toNat) + 1 := by omega
    iframe
    iexists (j + W32 1)
    iframe
    rw [hsub, chainSteps_succ, show start.toNat + (j.toNat - start.toNat) = j.toNat by omega]
    iframe
    ipureintro; omega
  have hjs : stop.toNat ≤ j.toNat := by simpa [uint.Z] using hlt
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hfin : j.toNat - start.toNat = stop.toNat - start.toNat := by
    rcases Hj with ⟨h1, h2 | h2⟩
    · omega
    · subst h2; omega
  rw [hfin, show BtcLean.Shrincs.chainSteps step x start.toNat (stop.toNat - start.toNat) =
    BtcLean.Shrincs.wotsCChainIter x start.toNat stop.toNat pkSeed height.toNat index.toNat
      chain.toNat from rfl]
  iapply HΦ $$ Hr

end
end ShrincsGo
end Perennial
