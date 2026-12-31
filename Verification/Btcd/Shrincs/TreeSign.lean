import Shrincs.AuthPath
import BtcLean.Crypto.Shrincs.Fors

/-!
  # Signing one FORS tree

  Go writes the selected leaf's preimage to the first 16 bytes. It then
  passes the remaining 208 bytes and two closures to `authPath`. Both
  closures capture the bottom-layer tree and keypair. The leaf closure
  also captures the seed and the hasher.

  Checked claims:
  * `sibling_bound` bounds the indices of all leaves in a sibling subtree.
  * `shr_xor1_u32` relates the Go sibling index to the natural number index.
  * `wpForsTreeSign` returns the spec's FORS root and writes its signature.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The sibling `(x >>> j) ^^^ 1` of a node of an `w`-bit index `x` at height
`j < w` heads a subtree whose leaves fit in `w` bits. -/
theorem sibling_bound (x w j : Nat) (hx : x < 2 ^ w) (hj : j < w) :
    (((x >>> j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ w := by
  have hw : 2 ^ w = 2 ^ (w - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : x >>> j < 2 ^ (w - j) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← hw]; exact hx
  have h2 : (x >>> j) ^^^ 1 < 2 ^ (w - j) :=
    Nat.xor_lt_two_pow h1 (Nat.one_lt_two_pow (by omega))
  rw [hw]
  exact Nat.mul_le_mul_right _ h2

/-- Go's `uint32` expression `x >> r ^ 1` is `(x >>> r) ^^^ 1` for `r < 32`. -/
theorem shr_xor1_u32 (x : w32) (r : w32) (hr : r.toNat < 32) :
    (x >>> W64 (uint.Z r) ^^^ W32 1).toNat = (x.toNat >>> r.toNat) ^^^ 1 := by
  rw [BitVec.toNat_xor, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  have : r.toNat % 18446744073709551616 = r.toNat := Nat.mod_eq_of_lt (by omega)
  simp [uint.Z, W64, W32, this]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

set_option maxHeartbeats 1200000 in
-- Both closures are inlined into the proof of the recursive call's precondition.
/-- Signing one FORS tree fills the output slice with the selected leaf's
secret preimage and the thirteen siblings, and returns that tree's root. -/
theorem wpForsTreeSign (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (out : GoSlice) (bs : List w8)
    (skSeed : Loc) (sk : List UInt8) (dk : DFrac) (i leaf : w32) (tree : w64) (keypair : w32)
    (hsk : sk.length = 16) (hb : bs.length = 224) (hi : i.toNat < 10)
    (ht : leaf.toNat >>> 13 = i.toNat) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ out ↦* bs ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"forsTreeSign"))
        (Val #out)) (Val #skSeed)) (Val #i)) (Val #leaf)) (Val #tree)) (Val #keypair))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.forsNode sk i.toNat 13 pkSeed
          0 tree.toNat keypair.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ out ↦* ofU8
          (BtcLean.Shrincs.forsSkGen sk pkSeed 0 tree.toNat keypair.toNat leaf.toNat ++
            BtcLean.Shrincs.concat ((List.range 13).map fun j =>
              BtcLean.Shrincs.forsNode sk ((leaf.toNat >>> j) ^^^ 1) j pkSeed 0 tree.toNat
                keypair.toNat)) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, Hout, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpForsPRFAddr K (W8 0) tree keypair leaf
  wp_apply wpPrfRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) skSeed sk dk hsk
    $$ [Hr adrs Hsk] as ⟨Hr, Ha, Hsk⟩
  · iframe
  wp_auto
  set pre := ofU8 (BtcLean.Shrincs.prf pkSeed sk
    (.forsPrf 0 tree.toNat keypair.toNat leaf.toNat)) with hpre
  have hp : pre.length = 16 := by
    simp only [hpre, ofU8, List.length_map, BtcLean.Shrincs.prf_length]
  have ws := array_window (V := w8) (GF := GF) sk_ptr 16 0 16 pre (DFrac.own 1)
    (by omega) le_rfl (by omega)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at ws
  icases ws $$ sk with ⟨Hs, Hsw⟩
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wp_slice_copy_int (V := w8) _ _ _ _ _ $$ [Hout Hs] as %r ⟨%Hr', Hout, Hs⟩
  · iframe
  have h2 : (pre.drop 0).take (16 - 0) = pre := by simp [List.take_of_length_le, hp]
  rw [h2, List.take_of_length_le (show pre.length ≤ bs.length by omega), hp]
  ihave %Hlen := ownSlice_len _ _ _ $$ Hout
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hout
  have hlen : sint.Z out.len = 224 := by
    have : (pre ++ bs.drop 16).length = (sint.Z out.len).toNat := Hlen.1
    simp only [List.length_append, hp, List.length_drop, hb] at this
    omega
  have hcut : 0 ≤ sint.Z (W64 16) ∧ sint.Z (W64 16) ≤ sint.Z out.len := by
    rw [hlen]; decide
  wp_auto
  simp only [show 0 ≤ sint.Z (W64 16) ∧ sint.Z (W64 16) ≤ sint.Z out.len ∧
    sint.Z out.len ≤ sint.Z out.cap from ⟨hcut.1, hcut.2, Hwf.2⟩, _root_.and_self, ↓reduceIte]
  wp_auto
  have splitOut (suffix : List w8) := ownSlice_split_all (GF := GF) (V := w8) (W64 16)
    out (DFrac.own 1) (pre ++ suffix) hcut
  simp only [show sint.nat (W64 16) = 16 from rfl, List.take_left' hp,
    List.drop_left' hp] at splitOut
  icases (splitOut (bs.drop 16)).1 $$ Hout with ⟨Hpre, Hauth⟩
  let N := fun j x => BtcLean.Shrincs.forsNode sk x j pkSeed 0 tree.toNat keypair.toNat
  let A := fun j x => BtcLean.Shrincs.Address.forsTree 0 tree.toNat keypair.toNat j x
  have hN : ∀ j x, (N j x).length = 16 := fun _ _ => BtcLean.Shrincs.forsNode_length ..
  have hstep : ∀ j x, N (j + 1) x = BtcLean.Shrincs.hashH pkSeed (A (j + 1) x)
      (N j (2 * x) ++ N j (2 * x + 1)) := by
    intro j x
    simp only [N, A, BtcLean.Shrincs.forsNode, Nat.shiftLeft_eq, pow_one, Nat.mul_comm]
  let R : IProp GF := iprop(t_ptr ↦ t ∗ tree_ptr ↦ tree ∗ keypair_ptr ↦ keypair ∗
    skSeed_ptr ↦ skSeed ∗ skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16))
  wp_apply wpAuthPath marshaled H HS t pkSeed _ leaf _ _ (2 ^ 32) le_rfl R N A hN hstep
    13 i (W32 13) (bs.drop 16) rfl (by omega) (by simp [hb])
    $$ [Hr t tree keypair skSeed Hsk Hauth] as ⟨Hr, HR, Hauth⟩
  · unfold R
    iframe
    isplitr
    · imodintro
      iintro %x %hx %Ψ Hr ⟨t, tree, keypair, skSeed, Hsk⟩ HΨ
      wp_auto
      wp_apply wpForsPRFAddr K (W8 0) tree keypair x
      wp_apply wpPrfRep marshaled H t pkSeed prfAdrs_ptr _ (DFrac.own 1) skSeed sk dk hsk
        $$ [Hr prfAdrs Hsk] as ⟨Hr, Ha, Hsk⟩
      · iframe
      wp_auto
      wp_apply wpForsTreeAddr K (W8 0) tree keypair (W32 0) x
      wp_apply wpFRep marshaled H t pkSeed leafAdrs_ptr _ (DFrac.own 1) sk_ptr _ (DFrac.own 1)
        (BtcLean.Shrincs.prf_length ..) $$ [Hr leafAdrs sk] as ⟨Hr, Hl, Hs⟩
      · iframe
      simp only [N, BtcLean.Shrincs.forsNode, BtcLean.Shrincs.forsSkGen]
      iapply HΨ $$ Hr
      iframe
    · imodintro
      iintro %j %x %Ψ ⟨t, tree, keypair, skSeed, Hsk⟩ HΨ
      wp_auto
      wp_apply wpForsTreeAddr K (W8 0) tree keypair j x
      iapply HΨ
      iframe
  unfold R
  icases HR with ⟨-, -, -, -, Hsk⟩
  simp only [authBytes, ht, ↓reduceIte, List.drop_drop, List.drop_of_length_le
    (show bs.length ≤ 16 + 13 * 16 by omega), List.append_nil]
  iapply HΦ
  iframe
  simp only [ofU8, List.map_append, BtcLean.Shrincs.forsSkGen]
  iapply (splitOut _).2
  iframe

end
end ShrincsGo
end Perennial
