import Shrincs.Chains
import Shrincs.HasherRep
import Shrincs.SliceFacts
/-!
  # The shared FORS and XMSS authentication path

  The left and right calls share one output buffer. Exactly one visits
  the selected leaf when it lies below this node. The other call must
  preserve every byte, including the path the first call may have written.

  Checked claims:
  * `authBytesStep` joins the child updates and the final sibling copy.
  * `wpAuthPath` returns the specified node and writes the path only for
    ancestors of the target. Both Go callbacks must satisfy their triples.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Go's `uint32` shift `x << 1` is `2 * x` when that is below `2 ^ 32`. -/
theorem shl1_u32 (x : w32) (h : 2 * x.toNat < 2 ^ 32) :
    (x <<< W64 1 : w32).toNat = 2 * x.toNat := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  simp only [show (W64 1 : w64).toNat = 1 from rfl, Nat.shiftLeft_eq]
  omega

/-- Go's `uint32` expression `x << 1 + 1` is `2 * x + 1` when that is below
`2 ^ 32`. -/
theorem shl1_add1_u32 (x : w32) (h : 2 * x.toNat + 1 < 2 ^ 32) :
    (x <<< W64 1 + W32 1 : w32).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, shl1_u32 x (by omega), show (W32 1 : w32).toNat = 1 from rfl]
  omega

/-- A node inside the selected subtree writes the path below it. Other subtrees
leave the caller's buffer unchanged. -/
def authBytes (N : Nat → Nat → List UInt8) (target h i : Nat) (bs : List w8) : List w8 :=
  if target >>> h = i then
    ofU8 (BtcLean.Shrincs.concat ((List.range h).map fun j => N j ((target >>> j) ^^^ 1))) ++
      bs.drop (h * 16)
  else bs

/-- Writing a path that fits preserves the buffer length. -/
theorem authBytesLength (N : Nat → Nat → List UInt8) (hn : ∀ j i, (N j i).length = 16)
    (target h i : Nat) (bs : List w8) (hb : h * 16 ≤ bs.length) :
    (authBytes N target h i bs).length = bs.length := by
  unfold authBytes
  split
  · have hl : ∀ x ∈ (List.range h).map (fun j => N j ((target >>> j) ^^^ 1)), x.length = 16 := by
      simp [hn]
    simp only [List.length_append, ofU8, List.length_map,
      BtcLean.Shrincs.concat_length_of_forall hl,
      List.length_range, List.length_drop]
    omega
  · rfl

/-- If the target is below this node, the two recursive calls followed by
the sibling copy write exactly the path below this node. -/
theorem authBytesStep (N : Nat → Nat → List UInt8) (hn : ∀ j i, (N j i).length = 16)
    (target h i : Nat) (bs : List w8) (ht : target >>> (h + 1) = i) :
    let both := authBytes N target h (2 * i + 1) (authBytes N target h (2 * i) bs)
    both.take (h * 16) ++ ofU8 (N h ((target >>> h) ^^^ 1)) ++ both.drop (h * 16 + 16) =
      authBytes N target (h + 1) i bs := by
  let path := ofU8 (BtcLean.Shrincs.concat ((List.range h).map fun j => N j ((target >>> j) ^^^ 1)))
  have hl : ∀ x ∈ (List.range h).map (fun j => N j ((target >>> j) ^^^ 1)), x.length = 16 := by
    simp [hn]
  have hp : path.length = h * 16 := by
    simp only [path, ofU8, List.length_map,
      BtcLean.Shrincs.concat_length_of_forall hl, List.length_range]
  have hb : authBytes N target h (2 * i + 1) (authBytes N target h (2 * i) bs) =
      path ++ bs.drop (h * 16) := by
    rw [Nat.shiftRight_succ] at ht
    by_cases hc : target >>> h = 2 * i
    · simp only [authBytes, ite_eq_right (show target >>> h ≠ 2 * i + 1 by omega),
        ite_eq_left hc, path]
    · simp only [authBytes, ite_eq_left (show target >>> h = 2 * i + 1 by omega),
        ite_eq_right hc, path]
  dsimp only
  rw [hb, List.take_left' hp, List.drop_append, List.drop_of_length_le (by omega),
    List.nil_append, hp,
    List.drop_drop, show h * 16 + 16 - h * 16 = 16 by omega]
  simp only [authBytes, ite_eq_left ht, List.range_succ, List.map_append, List.map_singleton,
    BtcLean.Shrincs.concat, List.flatten_append, List.flatten_singleton, path, ofU8,
    List.map_append,
    Nat.add_mul, Nat.one_mul]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

set_option maxHeartbeats 1200000 in
-- The induction symbolically executes both recursive calls and all three switch branches.
/-- Given a leaf function returning the nodes at level zero, an address
function and the parent hash equation, `authPath` returns the node at
`(height, index)` and writes its part of the target's authentication path. -/
theorem wpAuthPath (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics)
    (t : Loc) (pkSeed : List UInt8) (auth : GoSlice) (target : w32) (leaf adrs : GoFunc)
    (limit : Nat) (hlimit : limit ≤ 2 ^ 32)
    (R : IProp GF) (N : Nat → Nat → List UInt8) (A : Nat → Nat → BtcLean.Shrincs.Address)
    (hn : ∀ j i, (N j i).length = 16)
    (hc : ∀ j i, N (j + 1) i = BtcLean.Shrincs.hashH pkSeed (A (j + 1) i)
      (N j (2 * i) ++ N j (2 * i + 1))) (n : Nat) :
    ∀ (index height : w32) (bs : List w8), height.toNat = n →
    (index.toNat + 1) * 2 ^ n ≤ limit → n * 16 ≤ bs.length →
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ R ∗ auth ↦* bs ∗
        (□ ∀ (x : w32) (_ : x.toNat < limit) (Ψ : val → IProp GF),
          hasherRep marshaled t pkSeed -∗ R -∗
          (hasherRep marshaled t pkSeed -∗ R -∗
            Ψ #(array.mk 16 (ofU8 (N 0 x.toNat)) : GoArray w8 16)) -∗
          WP (App (Val #leaf) (Val #x)) {{ Ψ }}) ∗
        (□ ∀ (j i : w32) (Ψ : val → IProp GF), R -∗
          (R -∗ Ψ #(array.mk 22 (ofU8 (A j.toNat i.toNat).toBytes) : GoArray w8 22)) -∗
          WP (App (App (Val #adrs) (Val #j)) (Val #i)) {{ Ψ }}) : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"authPath"))
        (Val #auth)) (Val #index)) (Val #height)) (Val #target)) (Val #leaf)) (Val #adrs))
    {{ RET #(array.mk 16 (ofU8 (N n index.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ R ∗
        auth ↦* authBytes N target.toNat n index.toNat bs }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := HS.low
  induction n with
  | zero =>
    intro index height bs hh hi _
    simp only [pow_zero, Nat.mul_one] at hi
    obtain rfl : height = W32 0 := BitVec.eq_of_toNat_eq hh
    iintro %Φ ⟨#Hpkg, Hr, HR, Hauth, #HL, #HA⟩ HΦ
    wp_method_call
    wp_call
    wp_auto
    wp_bind (App (Val #leaf) (Val #index))
    iapply HL $$ %index %(by omega) Hr HR
    iintro Hr HR
    wp_auto
    rw [show authBytes N target.toNat 0 index.toNat bs = bs by
      simp [authBytes, ofU8, BtcLean.Shrincs.concat]]
    iapply HΦ
    iframe
  | succ n ih =>
    intro index height bs hh hi hb
    have hne : height ≠ W32 0 := fun h => by subst h; simp at hh
    iintro %Φ ⟨#Hpkg, Hr, HR, Hauth, #HL, #HA⟩ HΦ
    wp_method_call
    wp_call
    wp_auto
    simp only [hne, decide_false]
    wp_auto
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hi2 : (2 * index.toNat + 2) * 2 ^ n ≤ limit := by
      rw [pow_succ] at hi; nlinarith
    have hlt : 2 * index.toNat + 1 < 2 ^ 32 := by nlinarith
    have hsub : (height - W32 1).toNat = n := by
      rw [BitVec.toNat_sub, show (W32 1 : w32).toNat = 1 from rfl]; omega
    have hl := shl1_u32 index (by omega)
    have hr := shl1_add1_u32 index hlt
    wp_apply ih (index <<< W64 1) (height - W32 1) bs hsub (by rw [hl]; nlinarith) (by omega)
      $$ [Hr HR Hauth] as ⟨Hr, HR, Hauth⟩
    · iframe; isplitr
      · imodintro; iexact HL
      · imodintro; iexact HA
    wp_apply ih (index <<< W64 1 + W32 1) (height - W32 1)
      (authBytes N target.toNat n (index <<< W64 1).toNat bs) hsub (by rw [hr]; nlinarith)
      (by rw [authBytesLength N hn _ _ _ _ (by omega)]; omega)
      $$ [Hr HR Hauth] as ⟨Hr, HR, Hauth⟩
    · iframe; isplitr
      · imodintro; iexact HL
      · imodintro; iexact HA
    rw [hl, hr]
    set both := authBytes N target.toNat n (2 * index.toNat + 1)
      (authBytes N target.toNat n (2 * index.toNat) bs) with hboth
    have hlen : both.length = bs.length := by
      have h1 := authBytesLength N hn target.toNat n (2 * index.toNat) bs (by omega)
      rw [hboth, authBytesLength N hn _ _ _ _ (by omega), h1]
    have ho : W64 (uint.Z ((height - W32 1) * W32 16)) = W64 ((n * 16 : Nat) : Int) := by
      have : n < 33 := by
        by_contra! h
        have hx := Nat.pow_le_pow_right (n := 2) (by decide) (show 33 ≤ n by omega)
        nlinarith
      simp only [uint.Z, BitVec.toNat_mul, hsub, show (W32 16 : w32).toNat = 16 by rfl,
        Nat.mod_eq_of_lt (show n * 16 < 2 ^ 32 by omega)]
    ihave %Hlen := ownSlice_len _ _ _ $$ Hauth
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hauth
    have hbnd : 0 ≤ sint.Z (W64 ((n * 16 : Nat) : Int)) ∧
        sint.Z (W64 ((n * 16 : Nat) : Int)) ≤ sint.Z auth.len ∧
        sint.Z auth.len ≤ sint.Z auth.cap := by
      have : both.length = (sint.Z auth.len).toNat := Hlen.1
      rw [sint_W64_nat _ (by omega)]
      exact ⟨by omega, by omega, Hwf.2⟩
    have hsw : (target >>> W64 (uint.Z (height - W32 1))).toNat = target.toNat >>> n := by
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
      have hx : (W64 (uint.Z (height - W32 1))).toNat = n := by
        simp only [W64, uint.Z, BitVec.toNat_ofInt, hsub]
        have := height.isLt
        omega
      rw [hx]
    have hpar := Nat.shiftRight_succ target.toNat n
    have hs0 : target >>> W64 (uint.Z (height - W32 1)) = index <<< W64 1 ↔
        target.toNat >>> n = 2 * index.toNat := by
      rw [← hsw, ← hl]
      exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
    have hs1 : target >>> W64 (uint.Z (height - W32 1)) = index <<< W64 1 + W32 1 ↔
        target.toNat >>> n = 2 * index.toNat + 1 := by
      rw [← hsw, ← hr]
      exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
    by_cases hs : target.toNat >>> n = 2 * index.toNat
    case' pos =>
      simp only [hs0, hs, _root_.decide_true]
      wp_auto
      simp only [ho, hbnd, _root_.and_self, ↓reduceIte]
      wp_auto
      wp_apply wpCopyChunkInto auth both (n * 16) (by omega) right_ptr
        (ofU8 (N n (2 * index.toNat + 1)))
        (DFrac.own 1) (by simp [ofU8, hn]) $$ [Hauth right] as %v ⟨Hauth, right⟩
      · iframe
      have hstep := authBytesStep N hn target.toNat n index.toNat bs (by omega)
      dsimp only at hstep
      rw [← hboth, Nat.xor_one_of_even (Nat.even_iff.mpr (by omega)), hs] at hstep
      rw [hstep]
    case' neg =>
      simp only [hs0, hs, decide_false]
      wp_auto
      by_cases hs' : target.toNat >>> n = 2 * index.toNat + 1
      case' pos =>
        simp only [hs1, hs', _root_.decide_true]
        wp_auto
        simp only [ho, hbnd, _root_.and_self, ↓reduceIte]
        wp_auto
        wp_apply wpCopyChunkInto auth both (n * 16) (by omega) left_ptr
          (ofU8 (N n (2 * index.toNat)))
          (DFrac.own 1) (by simp [ofU8, hn]) $$ [Hauth left] as %v ⟨Hauth, left⟩
        · iframe
        have hstep := authBytesStep N hn target.toNat n index.toNat bs (by omega)
        dsimp only at hstep
        rw [← hboth, Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega)),
          show target.toNat >>> n - 1 = 2 * index.toNat by omega] at hstep
        rw [hstep]
      case' neg =>
        simp only [hs1, hs', decide_false]
        wp_auto
        have hstep : both = authBytes N target.toNat (n + 1) index.toNat bs := by
          simp only [hboth, authBytes, hs, hs', ite_eq_right
            (show target.toNat >>> (n + 1) ≠ index.toNat by omega), ↓reduceIte]
        rw [hstep]
    all_goals
      wp_bind (App (App (Val #adrs) (Val #height)) (Val #index))
      iapply HA $$ HR
      iintro HR
      wp_auto
      wp_apply wpH2Rep marshaled H t pkSeed a_ptr _ (DFrac.own 1) left_ptr right_ptr _ _
        (DFrac.own 1) (DFrac.own 1) (hn ..) (hn ..) $$ [Hr a left right] as ⟨Hr, Ha, Hl, Hrt⟩
      · iframe
      rw [hh, hc]
      iapply HΦ
      iframe

end
end ShrincsGo
end Perennial
