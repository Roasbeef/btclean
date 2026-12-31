import Shrincs.BalancedCacheRep

/-!
  # Copying precomputed siblings into an authentication path

  Each level reads a sibling in the top tree or in the cached bottom subtree.
  Go copies the nodes in order from the leaf to the root.

  Checked claims:
  * `cacheSibling` bounds the offset within a bottom subtree.
  * `wpWriteCachedSibling` writes the next node and preserves the prefix.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

/-- The low-bit mask is one less than the number of leaves. -/
theorem cacheMask (b : w8) (hb : b.toNat ≤ 32) :
    (W64 1 <<< W64 (uint.Z b) - W64 1).toNat = 2 ^ b.toNat - 1 := by
  have h1 : (W64 1 : w64).toNat = 1 := by rfl
  have hu : (W64 (uint.Z b)).toNat = b.toNat := by word
  have hpos := Nat.two_pow_pos b.toNat
  have hp : 2 ^ b.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hb
  rw [BitVec.toNat_sub, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    h1, hu, Nat.one_mul]; omega

/-- Masking an in-range leaf index preserves it. -/
theorem cacheLocal (i : w64) (b : w8) (hb : b.toNat ≤ 32) (hi : i.toNat < 2 ^ b.toNat) :
    i &&& (W64 1 <<< W64 (uint.Z b) - W64 1) = i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, cacheMask b hb, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hi]

/-- The high bits of the leaf index name a subtree below the split. -/
theorem cacheIndex (i : w64) (s b : w8) (hi : i.toNat < 2 ^ (s.toNat + b.toNat)) :
    (i >>> W64 (uint.Z b)).toNat < 2 ^ s.toNat := by
  have hu : (W64 (uint.Z b)).toNat = b.toNat := by word
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b.toNat), ← Nat.pow_add]
  exact hi

/-- Siblings below the split lie within the same bottom subtree. -/
theorem cacheSibling (i k b l : Nat) (hk : k + l = b) (hp : 0 < k) :
    let j := (i >>> l) ^^^ 1
    let a := (i >>> b) * 2 ^ k
    a ≤ j ∧ j - a < 2 ^ k := by
  have h : ((i >>> l) ^^^ 1) >>> k = i >>> b := by
    rw [Nat.shiftRight_xor_distrib, ← Nat.shiftRight_add, Nat.add_comm, hk,
      show (1 : Nat) >>> k = 0 by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.xor_zero]
  rw [Nat.shiftRight_eq_div_pow] at h
  dsimp only
  rw [← h]
  have hp' := Nat.two_pow_pos k
  constructor
  · exact Nat.div_mul_le_self _ _
  · rw [← Nat.mod_eq_sub_div_mul]
    exact Nat.mod_lt _ hp'

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The first `k` nodes of the path are serialized in order. -/
def pathFront (f : Nat → List UInt8) (k : Nat) : List w8 :=
  ofU8 (BtcLean.Shrincs.concat ((List.range k).map f))

/-- The unfilled tail of the path still contains zeros. -/
def pathFilled (f : Nat → List UInt8) (d k : Nat) : List w8 :=
  pathFront f k ++ List.replicate ((d - k) * 16) (zero_val w8)

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- The serialized prefix has sixteen bytes per sibling. -/
theorem pathFront_length (f : Nat → List UInt8) (hf : ∀ i, (f i).length = 16)
    (k : Nat) : (pathFront f k).length = k * 16 := by
  have h : ∀ x ∈ (List.range k).map f, x.length = 16 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hf i
  simp only [pathFront, ofU8, List.length_map, BtcLean.Shrincs.concat_length_of_forall h,
    List.length_range]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- Filling the next sibling preserves the length of the path. -/
theorem pathFilled_length (f : Nat → List UInt8) (hf : ∀ i, (f i).length = 16)
    (d k : Nat) (hk : k ≤ d) : (pathFilled f d k).length = d * 16 := by
  rw [pathFilled, List.length_append, List.length_replicate, pathFront_length f hf]; omega

/-- The copy at offset `16 * k` appends sibling `k` to the filled prefix. -/
theorem wpWriteCachedSibling (path : GoSlice) (p : Loc) (f : Nat → List UInt8) (d k : Nat)
    (hf : ∀ i, (f i).length = 16) (hk : k < d) (hd : d ≤ 255) :
    {{ (path ↦* pathFilled f d k ∗
        p ↦□ (array.mk 16 (ofU8 (f k)) : GoArray w8 16) : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.slice path w8 (W64 ((k * 16 : Nat) : Int)) path.len)))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) p) (W64 16 - W64 0)
          (W64 16 - W64 0))))
    {{ (n : w64), RET #n; path ↦* pathFilled f d (k + 1) }} := by
  iintro %Φ ⟨Hpath, #Hp⟩ HΦ
  ihave %Hlen := ownSlice_len $$ Hpath
  have hlen : (pathFilled f d k).length = (sint.Z path.len).toNat := Hlen.1
  rw [pathFilled_length f hf _ _ hk.le] at hlen
  have hcut : 0 ≤ sint.Z (W64 ((k * 16 : Nat) : Int)) ∧
      sint.Z (W64 ((k * 16 : Nat) : Int)) ≤ sint.Z path.len := by
    rw [sint_W64_nat _ (by omega)]; omega
  let front := pathFront f k
  have splitPath (tail : List w8) := ownSlice_split_all (GF := GF) (V := w8)
    _ path (DFrac.own 1) (front ++ tail) hcut
  have hz : front.length = k * 16 := pathFront_length f hf _
  simp only [sint_nat_W64_nat (k * 16) (by omega), List.take_left' hz,
    List.drop_left' hz] at splitPath
  unfold pathFilled
  rw [show (d - k) * 16 = 16 + (d - (k + 1)) * 16 by omega, List.replicate_add]
  icases (splitPath _).1 $$ Hpath with ⟨Hpre, Htail⟩
  have ws := array_window (V := w8) (GF := GF) p 16 0 16 (ofU8 (f k)) DFrac.discard
    (by omega) le_rfl (by omega)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at ws
  icases ws $$ Hp with ⟨Hs, -⟩
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wp_slice_copy_int (V := w8) _ _ _ ((ofU8 (f k)).drop 0 |>.take (16 - 0))
    DFrac.discard $$ [Htail Hs] as %r ⟨-, Htail, -⟩
  · iframe Hs; iframe
  have hfk : (ofU8 (f k)).length = 16 := by simp [ofU8, hf]
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le hfk.le, hfk,
    List.drop_left' (List.length_replicate ..), List.take_of_length_le (by simp [hfk])]
  iapply HΦ
  have hnext : pathFront f (k + 1) = front ++ ofU8 (f k) := by
    simp [front, pathFront, List.range_succ, BtcLean.Shrincs.concat, ofU8]
  rw [hnext, List.append_assoc]
  iapply (splitPath _).2
  iframe

/-- A non-root row contains a sixteen-byte node at each in-range column.
The two Go indices satisfy the signed bounds required for slice access. -/
theorem cachedRows_acc (st : Structure) (sk pkSeed : List UInt8) (i d p : Nat)
    (rows : GoSlice) (j : w8) (idx : w64) (k : Nat)
    (hj : 0 < j.toNat ∧ j.toNat ≤ p) (hk : k < 2 ^ j.toNat) (hi : sint.Z idx = k) :
    (cachedRows st sk pkSeed i d p rows : IProp GF) ⊢
      ∃ (rl : List GoSlice) (r : GoSlice), rows ↦*□ rl ∗
        ⌜0 ≤ sint.Z (W64 (uint.Z j)) ∧ sint.Z (W64 (uint.Z j)) < sint.Z rows.len⌝ ∗
        ⌜rl[(sint.Z (W64 (uint.Z j))).toNat]? = some r⌝ ∗
        ⌜0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z r.len⌝ ∗
        sliceIndexRef node (sint.Z idx) r ↦□ array.mk 16 (ofU8
          (BtcLean.Shrincs.fxmssNode sk (i * 2 ^ j.toNat + k)
            (255 - (d + j.toNat)) pkSeed true st.Depth'.toNat)) := by
  unfold cachedRows rowsBelow
  iintro ⟨%rl, %root, #Hrows, -, -, #Htail⟩
  icases Htail $$ %j.toNat %hj with ⟨%r, %hr, #Hr⟩
  ihave %Hrl := ownSlice_len _ _ _ $$ Hrows
  ihave %Hlen := ownSlice_len _ _ _ $$ Hr
  let R := fun k => BtcLean.Shrincs.fxmssNode sk (i * 2 ^ j.toNat + k)
    (255 - (d + j.toNat)) pkSeed true st.Depth'.toNat
  have hrl : rl.length = (sint.Z rows.len).toNat := Hrl.1
  have hlen : (nodeRow (2 ^ j.toNat) R).length = (sint.Z r.len).toNat := Hlen.1
  simp only [nodeRow, List.length_map, List.length_range] at hlen
  have hl : (nodeRow (2 ^ j.toNat) R)[(sint.Z idx).toNat]? = some (array.mk 16 (ofU8 (R k))) := by
    rw [hi, Int.toNat_natCast]; exact nodeRowLookup _ _ _ hk
  have hpos : 0 ≤ sint.Z idx := by omega
  icases ownSlice_elem_acc _ _ r DFrac.discard _ hpos hl $$ Hr with ⟨#Hp, -⟩
  have hbound := (List.getElem?_eq_some_iff.mp hr).choose
  have hi' : sint.Z (W64 (uint.Z j)) = j.toNat := by word
  iexists rl, r
  unfold R
  iframe Hrows Hp
  rw [hi', Int.toNat_natCast]
  isplitr
  · ipureintro; omega
  isplitr
  · ipureintro; exact hr
  ipureintro; omega

end ShrincsGo
end Perennial
