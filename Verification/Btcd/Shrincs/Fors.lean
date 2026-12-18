import Shrincs.ForsLanes
import Shrincs.GoSemantics
import Shrincs.Address
import Shrincs.Base2b

/-!
  # FORS public key from a signature

  `(*hasher).forsPubKeyFromSig(sig, digest, layer, tree, keypair)` splits
  the digest into ten 13-bit leaf indexes and climbs the ten FORS trees four
  at a time through the hasher's lanes. For each batch of `count =
  min(4, 10 - base)` trees it writes each tree's revealed preimage into a lane
  with `set(i, 0, leaf, sk, nil)` and compresses the lanes, which computes `F`
  of every preimage; then for each of the 13 levels it writes the current node
  and its authentication-path sibling, in the order the leaf index's bit
  picks, with `set(i, j + 1, leaf >> (j + 1), &left, &right)` and compresses,
  which computes `H` of every pair. It copies the batch's roots into a
  160-byte buffer, and finally compresses the buffer with `tweak`. This module
  proves it returns the spec's `forsPubkeyFromSig`.

  The lanes are carried as `hasherLanesRep` (`ForsLanes.lean`): the leaf loop
  keeps, for every lane written so far, the tail that `set` stored; the level
  loop keeps, for every lane of the batch, the output node, which is the
  spec's `merkleAuthRoot` climbed that many levels. The `uint32` leaf index
  `f << 13 + idx[f]` cannot wrap, since `f < 10` and `idx[f] < 2 ^ 13`.

  Go's `(*node)(sig[f*224:])` converts a slice to an array pointer, a step
  Perennial does not model; `SliceToNodePtrContract` states it as a
  hypothesis, the way `SliceToNodeContract` states the by-value conversion.

  Checked claims:
  - `wpForsPubKeyFromSig`: for a 2240-byte signature, `forsPubKeyFromSig`
    returns `forsPubkeyFromSig sig digest pkSeed layer tree keypair`.
  - `wpMinLaneCount`: `min(4, 10 - 4 * k)` returns the batch size.
  - `forsPubkeyFromSig_eq`: the spec's FORS key is `T_k` of the ten
    `forsTreeRoot`s.
  - `slice_slice_spec`: a slice of a slice is a slice of the original.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-! ## Stopgaps

  The declarations in this section are private copies of lemmas that live in
  modules above this one (`WotsPubKey.lean`, `Xmss.lean`,
  `SemanticsConsistent.lean`), which FORS no longer imports. They belong in a
  module below both FORS and WOTS, such as `GoSemantics.lean`; once they move
  there, these copies go. -/

/-- An `int` built from a natural number below `2 ^ 63` has that value. -/
private theorem sint_W64_nat (k : Nat) (h : k < 2 ^ 63) : sint.Z (W64 (k : Int)) = k := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega

/-- The `int` index of a natural number below `2 ^ 63` is that number. -/
private theorem sint_nat_W64_nat (k : Nat) (h : k < 2 ^ 63) : sint.nat (W64 (k : Int)) = k := by
  simp only [sint.nat, sint_W64_nat k h]; omega

/-- Go's `bs[a:b]` of the bytes of `s` is the bytes of the spec's
`slice s a b`. -/
private theorem subslice_ofU8 (s : List UInt8) (a b : Nat) :
    subslice a b (ofU8 s) = ofU8 (BtcLean.Shrincs.slice s a b) := by
  simp only [subslice, ofU8, BtcLean.Shrincs.slice, List.map_drop, List.map_take]
  rw [List.drop_take]

/-- In an `n`-byte buffer that holds the `r` 16-byte nodes `P` followed by
zeros, replacing the 16 bytes at offset `16 * r` with `x`, when they fit,
gives the nodes `P ++ [x]` followed by zeros. -/
private theorem tips_step (n : Nat) (P : List (List UInt8)) (hP : ∀ p ∈ P, p.length = 16)
    (x : List UInt8) (r : Nat) (hr : 16 * r + 16 ≤ n) (hPr : P.length = r) :
    (ofU8 (BtcLean.Shrincs.concat P) ++ List.replicate (n - 16 * r) (W8 0)).take (16 * r) ++
        ofU8 x ++
        (ofU8 (BtcLean.Shrincs.concat P) ++ List.replicate (n - 16 * r) (W8 0)).drop
          (16 * r + 16) =
      ofU8 (BtcLean.Shrincs.concat (P ++ [x])) ++
        List.replicate (n - 16 * (r + 1)) (W8 0) := by
  have hlen : (ofU8 (BtcLean.Shrincs.concat P)).length = 16 * r := by
    simp only [ofU8, List.length_map, BtcLean.Shrincs.concat_length_of_forall hP, hPr]
    ring
  set A := ofU8 (BtcLean.Shrincs.concat P) with hA
  have h1 : (A ++ List.replicate (n - 16 * r) (W8 0)).take (16 * r) = A := by
    rw [← hlen, List.take_left]
  have h2 : (A ++ List.replicate (n - 16 * r) (W8 0)).drop (16 * r + 16) =
      List.replicate (n - 16 * (r + 1)) (W8 0) := by
    rw [show 16 * r + 16 = A.length + 16 by omega, List.drop_append, List.drop_replicate,
      List.drop_of_length_le (by omega), List.nil_append]
    congr 1
    omega
  rw [h1, h2, hA]
  simp only [BtcLean.Shrincs.concat, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, ofU8, List.map_append]

/-- Climbing `k + 1` levels of an authentication path is climbing `k` levels
and then hashing in the sibling at level `k`, on the left when bit `k` of
the leaf index is set. -/
private theorem merkleAuthRoot_succ (pkSeed : List UInt8)
    (parent : Nat → Nat → BtcLean.Shrincs.Address)
    (leafIndex : Nat) (auth node : List UInt8) (k : Nat) :
    BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafIndex auth node (k + 1) =
      if (leafIndex >>> k) % 2 = 1 then
        BtcLean.Shrincs.hashH pkSeed (parent (k + 1) (leafIndex >>> (k + 1)))
          (BtcLean.Shrincs.slice auth (k * 16) ((k + 1) * 16) ++
            BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafIndex auth node k)
      else
        BtcLean.Shrincs.hashH pkSeed (parent (k + 1) (leafIndex >>> (k + 1)))
          (BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafIndex auth node k ++
            BtcLean.Shrincs.slice auth (k * 16) ((k + 1) * 16)) := by
  simp only [BtcLean.Shrincs.merkleAuthRoot, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Climbing an authentication path from a 16-byte node gives a 16-byte
node. -/
private theorem merkleAuthRoot_length (pkSeed : List UInt8)
    (parent : Nat → Nat → BtcLean.Shrincs.Address)
    (leafIndex : Nat) (auth node : List UInt8) (k : Nat) (h : node.length = 16) :
    (BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafIndex auth node k).length = 16 := by
  induction k with
  | zero => simpa [BtcLean.Shrincs.merkleAuthRoot] using h
  | succ k ih =>
    rw [merkleAuthRoot_succ]
    split <;> exact BtcLean.Shrincs.hashH_length ..

/-- Go's `(x >> k) & 1 == 1` on a `uint32` is the spec's `(x >>> k) % 2 = 1`. -/
private theorem bit_u32 (x : w32) (k : w64) :
    ((x >>> k) &&& W32 1 = W32 1) ↔ (x.toNat >>> k.toNat) % 2 = 1 := by
  have h1 : (W32 1 : w32).toNat = 2 ^ 1 - 1 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight] at this
    simpa using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight]
    simpa using h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A slice that owns a non-empty list `bs` owns the array of `bs` at its
base pointer, and gets back its slice ownership when given that array. -/
private theorem ownSlice_array_acc (s : GoSlice) (bs : List w8) (dq : DFrac) (h : bs ≠ []) :
    (s ↦*{dq} bs : IProp GF) ⊢
      typedPointsto s.ptr (array.mk (sint.Z s.len) bs) dq ∗
      (typedPointsto s.ptr (array.mk (sint.Z s.len) bs) dq -∗ s ↦*{dq} bs) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨H, %Hc⟩)
  · exact absurd H.2 h
  · iframe
    iintro H
    iright
    iframe
    ipureintro; exact Hc

end

/-- A 16-byte array whose contents are `L` is `array.mk 16 L`. -/
private theorem node_ext [GooseExts] (x : GoArray w8 16) (L : List w8) (h : x.arr = L) :
    x = array.mk 16 L := by
  cases x; simp_all

/-! ## The spec's FORS key, tree by tree -/

/-- The root of FORS tree `i` that a signature `s` implies, for leaf digits
`D`: `F` of the tree's revealed preimage, climbed through its 13-level
authentication path, as the spec's `forsPubkeyFromSig` computes it. -/
def forsTreeRoot (s : List UInt8) (D : List Nat) (pkSeed : List UInt8)
    (layer tree keypair i : Nat) : List UInt8 :=
  let leaf := i * 2 ^ 13 + D.getD i 0
  BtcLean.Shrincs.merkleAuthRoot pkSeed (fun h j => .forsTree layer tree keypair h j) leaf
    (BtcLean.Shrincs.slice s (i * 224 + 16) (i * 224 + 224))
    (BtcLean.Shrincs.hashF pkSeed (.forsTree layer tree keypair 0 leaf)
      (BtcLean.Shrincs.slice s (i * 224) (i * 224 + 16))) 13

/-- A slice of a slice is a slice of the original, when the inner range
fits in the outer. -/
theorem slice_slice_spec (x : List UInt8) (a b c d : Nat) (h : a + d ≤ b) :
    BtcLean.Shrincs.slice (BtcLean.Shrincs.slice x a b) c d =
      BtcLean.Shrincs.slice x (a + c) (a + d) := by
  simp only [BtcLean.Shrincs.slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

/-- The spec's FORS key recovery is `T_k` of the ten tree roots
`forsTreeRoot`, for the digest's 13-bit digits. -/
theorem forsPubkeyFromSig_eq (s dg pkSeed : List UInt8) (layer tree keypair : Nat) :
    BtcLean.Shrincs.forsPubkeyFromSig s dg pkSeed layer tree keypair =
      BtcLean.Shrincs.tK pkSeed (.forsRoots layer tree keypair) (BtcLean.Shrincs.concat
        ((List.range 10).map (forsTreeRoot s (BtcLean.Shrincs.base2b dg 13 10) pkSeed layer tree
          keypair))) := by
  have h1 : BtcLean.Shrincs.sphxForsHeight = 13 := by decide
  have h2 : BtcLean.Shrincs.sphxForsCount = 10 := by decide
  unfold BtcLean.Shrincs.forsPubkeyFromSig
  rw [h1, h2]
  dsimp only
  refine congrArg (fun l => BtcLean.Shrincs.tK pkSeed (.forsRoots layer tree keypair)
    (BtcLean.Shrincs.concat l)) ?_
  apply List.map_congr_left
  intro i _
  simp only [forsTreeRoot]
  rw [show i * 16 * (13 + 1) = i * 224 by ring, show i * 224 + 16 * (13 + 1) = i * 224 + 224 by
    ring]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Go's `[16]byte(s)` on a byte slice holding the 16 bytes `bs` returns the
array of `bs` and keeps the slice. A private copy of `WotsPubKey`'s
`SliceToNodeContract`, which should move below both modules. -/
private def SliceToNodeContract : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac), bs.length = 16 →
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte) node.ty))) (Val #s))
    {{ RET #(array.mk 16 bs : GoArray w8 16); s ↦*{dq} bs }}

/-- Go's `(*node)(s)` on a byte slice of length at least 16 returns the slice's
base pointer and needs no ownership: the conversion only checks the length.
Perennial has no step for converting a slice to an array pointer, so callers
assume this contract. -/
def SliceToNodePtrContract : Prop :=
  ∀ (s : GoSlice), 16 ≤ sint.Z s.len →
    {{ (emp : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte)
        (go.GoType.PointerType node.ty)))) (Val #s))
    {{ RET #s.ptr; emp }}

/-- Go's `min(4, 10 - b)` for a batch start `b = 4 * k < 10` returns the batch
size `min 4 (10 - 4 * k)`. -/
theorem wpMinLaneCount (k : Nat) (hk : 4 * k < 10) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [go.int, go.int])) (Val #(W64 4)))
        (Val #(W64 10 - W64 ((4 * k : Nat) : Int))))
    {{ RET #(W64 ((min 4 (10 - 4 * k) : Nat) : Int)); True }} := by
  iintro %Φ _ HΦ
  wp_func_call
  wp_call
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · wp_auto
    rw [show (W64 ((min 4 (10 - 4 * 0) : Nat) : Int) : w64) = W64 4 from rfl]
    iapply HΦ $$ %trivial
  · wp_auto
    rw [show (W64 ((min 4 (10 - 4 * 1) : Nat) : Int) : w64) = W64 4 from rfl]
    iapply HΦ $$ %trivial
  · wp_auto
    rw [show (W64 ((min 4 (10 - 4 * 2) : Nat) : Int) : w64) = W64 10 - W64 ((4 * 2 : Nat) : Int)
      from rfl]
    iapply HΦ $$ %trivial

set_option maxHeartbeats 1000000 in
-- The three nested loops of the four-lane climb make one long proof script,
-- which needs more than the default heartbeat budget.
/-- **`forsPubKeyFromSig` is the spec's FORS key recovery.** On a hasher
keyed to `pkSeed`, `t.forsPubKeyFromSig(sig, digest, layer, tree, keypair)`
for a signature slice holding `s` of 2240 bytes and a digest slice holding
`dg` returns `forsPubkeyFromSig s dg pkSeed layer tree keypair`, and gives
the hasher, the signature and the digest back. -/
theorem wpForsPubKeyFromSig (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled)
    (HC : SliceToNodeContract (GF := GF)) (HP : SliceToNodePtrContract (GF := GF)) (t : Loc)
    (pkSeed : List UInt8)
    (sig : GoSlice) (s : List UInt8) (ds : DFrac) (digest : GoSlice) (dg : List UInt8)
    (dd : DFrac) (layer : w8) (tree : w64) (keypair : w32) (hs : s.length = 2240) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        digest ↦*{dd} ofU8 dg : IProp GF) }}
      (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"forsPubKeyFromSig"))
        (Val #sig)) (Val #digest)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.forsPubkeyFromSig s dg pkSeed layer.toNat
          tree.toNat keypair.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗ digest ↦*{dd} ofU8 dg }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.lanes_type
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hd⟩ HΦ
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  have hslen : (ofU8 s).length = 2240 := by simp [ofU8, hs]
  have hlen : sint.Z sig.len = 2240 := by
    have h1 : 2240 = (sint.Z sig.len).toNat := hslen ▸ Hsl.1
    omega
  wp_method_call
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
  wp_apply wpForsTreeAddr K layer tree keypair (W32 0) (W32 0)
  icases hasherRep_lanes marshaled t pkSeed $$ Hr with ⟨%lv0, Hr⟩
  set PA := BtcLean.Shrincs.Address.forsTree layer.toNat tree.toNat keypair.toNat
    (W32 0 : w32).toNat (W32 0 : w32).toNat with hPA
  wp_apply wpSetPrefixRep K marshaled t pkSeed lv0 prefix_ptr (ofU8 PA.toBytes) (DFrac.own 1)
    (by simp [BtcLean.Shrincs.Address.toBytes_length]) $$ [Hr «prefix»] as ⟨Hr, Hpre⟩
  · iframe
  have hpa : (W32 0 : w32).toNat = 0 := rfl
  set HEAD : GoArray w8 16 := array.mk 16 (List.take 16 (ofU8 PA.toBytes)) with hHEAD
  set leafN : Nat → Nat := fun f => f * 2 ^ 13 + D.getD f 0 with hleafN
  have hleafAll : ∀ (f : Nat) (hf : f < D.length),
      (W32 ((f : Nat) : Int) <<< W64 13 + BitVec.ofNat 32 D[f]).toNat = leafN f := by
    intro f hf
    have hDf : D[f] < 2 ^ 13 := hDlt _ (List.getElem_mem hf)
    have hf10 : f < 10 := by omega
    rw [hleafN]; dsimp only
    rw [List.getD_eq_getElem _ _ hf]
    have hsh : (W32 ((f : Nat) : Int) <<< W64 13).toNat = f * 2 ^ 13 % 2 ^ 32 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      simp [W32, W64]
    rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat]
    omega
  set skB : Nat → List UInt8 := fun f => BtcLean.Shrincs.slice s (224 * f) (224 * f + 16)
    with hskB
  set AU : Nat → List UInt8 := fun f => BtcLean.Shrincs.slice s (224 * f + 16) (224 * f + 224)
    with hAU
  set parent : Nat → Nat → BtcLean.Shrincs.Address :=
    fun h j => .forsTree layer.toNat tree.toNat keypair.toNat h j with hparent
  set node0 : Nat → List UInt8 := fun f => BtcLean.Shrincs.hashF pkSeed
    (.forsTree layer.toNat tree.toNat keypair.toNat 0 (leafN f)) (skB f) with hnode0
  set climb : Nat → Nat → List UInt8 := fun f q =>
    BtcLean.Shrincs.merkleAuthRoot pkSeed parent (leafN f) (AU f) (node0 f) q with hclimb
  set sib : Nat → Nat → List UInt8 := fun f q =>
    BtcLean.Shrincs.slice s (224 * f + 16 * q + 16) (224 * f + 16 * q + 32) with hsib
  set hpair : Nat → Nat → List UInt8 := fun f q =>
    if (leafN f >>> q) % 2 = 1 then sib f q ++ climb f q else climb f q ++ sib f q with hhpair
  set hTail : Nat → Nat → GoArray w8 48 := fun f q =>
    array.mk 48 (ofU8 (BtcLean.Shrincs.toBytesBE 2 (q + 1) ++
      BtcLean.Shrincs.toBytesBE 4 (leafN f >>> (q + 1)) ++ hpair f q) ++ padTail 54) with hhTail
  have climb_length : ∀ f q, (climb f q).length = 16 := by
    intro f q
    simp only [hclimb]
    exact merkleAuthRoot_length _ _ _ _ _ _ (by
      simp only [hnode0]; exact BtcLean.Shrincs.hashF_length _ _ _)
  have hpair_length : ∀ f q, f < 10 → q < 13 → (hpair f q).length = 32 := by
    intro f q hf hq
    have h1 := climb_length f q
    have h2 : (sib f q).length = 16 := by
      simp only [hsib, BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
    simp only [hhpair]; split_ifs <;> simp [h1, h2]
  have climb_succ : ∀ f q, q < 13 → climb f (q + 1) =
      BtcLean.Shrincs.hashH pkSeed (parent (q + 1) (leafN f >>> (q + 1))) (hpair f q) := by
    intro f q hq
    simp only [hhpair, hclimb, hsib, hAU, hparent]
    rw [merkleAuthRoot_succ,
      slice_slice_spec s (224 * f + 16) (224 * f + 224) (q * 16) ((q + 1) * 16) (by omega),
      show 224 * f + 16 + q * 16 = 224 * f + 16 * q + 16 by ring,
      show 224 * f + 16 + (q + 1) * 16 = 224 * f + 16 * q + 32 by ring]
    split_ifs <;> rfl
  have hsk_len : ∀ f < 10, (skB f).length = 16 := by
    intro f hf
    simp only [hskB, BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
  have hHEADarr : HEAD.arr = ofU8 ((BtcLean.Shrincs.Address.pack layer.toNat tree.toNat
      BtcLean.Shrincs.slForsTree keypair.toNat 0 0).take 16) := by
    rw [hHEAD, hPA, hpa]; simp only [ofU8, List.map_take]; rfl
  set root : Nat → List UInt8 := fun f => forsTreeRoot s D pkSeed layer.toNat tree.toNat
    keypair.toNat f with hroot
  have root_climb : ∀ f, root f = climb f 13 := by
    intro f
    simp only [hroot, hclimb, forsTreeRoot, hAU, hnode0, hskB, hparent, hleafN]
    rw [Nat.mul_comm f 224]
  have root_length : ∀ f, (root f).length = 16 := fun f => (root_climb f) ▸ climb_length f 13
  ihave IH : iprop(∃ (k : Nat) (lv : lanes),
      "base" ∷ base_ptr ↦ W64 ((4 * k : Nat) : Int) ∗
      "roots" ∷ roots_ptr ↦ (array.mk 160 (ofU8 (BtcLean.Shrincs.concat
          ((List.range (min (4 * k) 10)).map root)) ++
          List.replicate (160 - 16 * min (4 * k) 10) (W8 0)) : GoArray w8 160) ∗
      "Hr" ∷ hasherLanesRep marshaled t pkSeed lv ∗
      "%Hk" ∷ ⌜k ≤ 3 ∧ lv.head' = HEAD⌝) $$ [base roots Hr]
  · iexists 0, { head' := HEAD, tail' := lv0.tail', out' := lv0.out' }
    iframe
    ipureintro; exact ⟨by omega, rfl⟩
  wp_for IH
  obtain ⟨hk3, hhead⟩ := Hk
  have hbz : sint.Z (W64 ((4 * k : Nat) : Int)) = ((4 * k : Nat) : Int) := sint_W64_nat _ (by omega)
  by_cases hlt : sint.Z (W64 ((4 * k : Nat) : Int)) < sint.Z (W64 10)
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hk2 : 4 * k < 10 := by
      rw [hbz, show sint.Z (W64 10) = 10 from rfl] at hlt; omega
    wp_apply wpMinLaneCount k hk2
    set cnt := min 4 (10 - 4 * k) with hcnt
    have hcnt4 : cnt ≤ 4 := by omega
    have hcnt10 : 4 * k + cnt ≤ 10 := by omega
    ihave JH : iprop(∃ (m : Nat) (iv : w64) (lv : lanes),
        "ri" ∷ «$range_i_ptr» ↦ W64 (m : Int) ∗ "i" ∷ i_ptr ↦ iv ∗
        "Hr" ∷ hasherLanesRep marshaled t pkSeed lv ∗
        "%Hm" ∷ ⌜m ≤ cnt ∧ lv.head' = HEAD ∧ ∀ i' < m, lv.tail'.arr[i']? =
          some (array.mk 48 (ShrincsLanes.laneTail 0 (leafN (4 * k + i'))
            (skB (4 * k + i'))))⌝) $$ [«$range_i» i Hr]
    · iexists 0, _, lv
      iframe
      ipureintro; exact ⟨by omega, hhead, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    wp_for JH
    obtain ⟨hmc, hhead', htl⟩ := Hm
    ihave %Hlv := hasherLanesRep_len marshaled t pkSeed lv $$ Hr
    have hmz : sint.Z (W64 (m : Int)) = (m : Int) := sint_W64_nat _ (by omega)
    have hcz : sint.Z (W64 (cnt : Int)) = (cnt : Int) := sint_W64_nat _ (by omega)
    by_cases hml : sint.Z (W64 (m : Int)) < sint.Z (W64 (cnt : Int))
    · simp only [hml, _root_.decide_true, ↓reduceIte]
      wp_auto
      have hm : m < cnt := by omega
      set fN := 4 * k + m with hfN
      have hfN10 : fN < 10 := by omega
      rw [show W64 ((4 * k : Nat) : Int) + W64 (m : Int) = W64 ((fN : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega]
      have hfz : sint.Z (W64 ((fN : Nat) : Int)) = fN := sint_W64_nat _ (by omega)
      have hib : 0 ≤ sint.Z (W64 ((fN : Nat) : Int)) ∧ sint.Z (W64 ((fN : Nat) : Int)) < 10 := by
        rw [hfz]; omega
      simp only [hib, _root_.and_self, ↓reduceIte]
      rw [hfz]
      have hfD : fN < D.length := by omega
      icases array_acc (V := w32) idx_ptr (fN : Int) _ _ _ (BitVec.ofNat 32 D[fN])
        (by omega) (by simp [List.getElem?_map, List.getElem?_eq_getElem hfD]) $$ Hidx with
        ⟨He, Hidx⟩
      wp_auto
      ihave Hidx := Hidx $$ %_ He
      rw [show ((fN : Int)).toNat = fN from rfl,
        show (array.mk 10 (List.map (fun d => BitVec.ofNat 32 d) D) : GoArray w32 10).arr =
          List.map (fun d => BitVec.ofNat 32 d) D from rfl, ← List.map_set, List.set_getElem_self]
      rw [show W64 ((fN : Nat) : Int) * W64 224 = W64 ((224 * fN : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_mul, BitVec.toNat_ofInt]
        push_cast; omega]
      have hlo := sint_W64_nat (224 * fN) (by omega)
      have hb : 0 ≤ sint.Z (W64 ((224 * fN : Nat) : Int)) ∧
          sint.Z (W64 ((224 * fN : Nat) : Int)) ≤ sint.Z sig.len ∧
          sint.Z sig.len ≤ sint.Z sig.cap := by
        rw [hlo]; omega
      simp only [hb, _root_.and_self, ↓reduceIte]
      wp_apply HP (slice.slice sig w8 (W64 ((224 * fN : Nat) : Int)) sig.len) (by
        simp only [slice.slice]; rw [show sint.Z (sig.len - W64 ((224 * fN : Nat) : Int)) =
          sint.Z sig.len - sint.Z (W64 ((224 * fN : Nat) : Int)) by word, hlo]; omega)
      iintro -
      wp_auto
      have hhi := sint_W64_nat (224 * fN + 16) (by omega)
      have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 ((224 * fN : Nat) : Int))
        (W64 ((224 * fN + 16 : Nat) : Int)) sig ds (ofU8 s) ⟨by omega, by omega, by omega⟩
      rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hsplit
      icases hsplit.1 $$ Hs with ⟨S1, S2, S3⟩
      have hsk : (skB fN).length = 16 := by
        simp only [hskB, BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
      have hskl : sint.Z (slice.slice sig w8 (W64 ((224 * fN : Nat) : Int))
          (W64 ((224 * fN + 16 : Nat) : Int))).len = ((16 : Nat) : Int) := by
        simp only [slice.slice]
        rw [show sint.Z (W64 ((224 * fN + 16 : Nat) : Int) - W64 ((224 * fN : Nat) : Int)) =
          sint.Z (W64 ((224 * fN + 16 : Nat) : Int)) - sint.Z (W64 ((224 * fN : Nat) : Int)) by
            word, hhi, hlo]
        push_cast; ring
      icases ownSlice_array_acc _ (ofU8 (skB fN)) ds (by
        intro h; have := congrArg List.length h; simp [ofU8, hsk] at this) $$ S2 with ⟨Sa, Sw⟩
      rw [show (slice.slice sig w8 (W64 ((224 * fN : Nat) : Int))
          (W64 ((224 * fN + 16 : Nat) : Int))).ptr =
          sliceIndexRef w8 (sint.Z (W64 ((224 * fN : Nat) : Int))) sig from rfl]
      ihave Sa := (array_cast _ hskl _ ds).1 $$ Sa
      wp_apply wpLanesSetNilRep K marshaled t pkSeed lv m (by omega) (W16 0)
        (W32 (fN : Int) <<< W64 13 + BitVec.ofNat 32 D[fN])
        (sliceIndexRef w8 (sint.Z (W64 ((224 * fN : Nat) : Int))) sig) (skB fN) ds hsk
        $$ [Hr Sa] as ⟨Hr, Sa⟩
      · iframe
      ihave Sa := (array_cast _ hskl _ ds).2 $$ Sa
      ihave S2 := Sw $$ Sa
      ihave Hs := hsplit.2 $$ [S1 S2 S3]
      · iframe
      rw [hleafAll fN hfD]
      wp_for_post
      rw [show W64 (m : Int) + W64 1 = W64 (((m + 1 : Nat)) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega]
      iframe
      iexists m + 1, W64 (m : Int), _
      iframe
      ipureintro
      refine ⟨by omega, hhead', ?_⟩
      intro i' hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
      · rw [List.getElem?_set_ne (by omega)]; exact htl i' hi'
      · rw [List.getElem?_set_self (by omega)]
    · simp only [hml, decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      have hmc' : m = cnt := by omega
      rw [hmc'] at htl
      obtain ⟨-, hlt4, hlo4, hpk⟩ := Hlv
      wp_apply wpCompressRep marshaled H t pkSeed lv cnt hcnt4 $$ [Hpkg Hr] as Hr
      · iframe
      set pre := ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) with hpre
      have hout0 : ∀ i' < cnt, (compressLanes pre lv cnt).out'.arr[i']? =
          some (array.mk 16 (ofU8 (climb (4 * k + i') 0))) := by
        intro i' hi'
        have hti := htl i' hi'
        rw [List.getElem?_eq_some_iff] at hti
        obtain ⟨hti1, hti2⟩ := hti
        simp only [compressLanes]
        rw [List.getElem?_eq_getElem (by simp [compressOuts]; omega),
          compressOuts_getElem pre lv cnt i' hi' (by omega), hti2, hhead']
        congr 1
        apply node_ext
        rw [hHEADarr]
        exact compressLane_hashF pkSeed hpk _ _ _ _ 0 _ _ (by norm_num) (hsk_len _ (by omega)) _ rfl
      ihave CH : iprop(∃ (jn : Nat) (jv : w64) (lv : lanes),
          "rj" ∷ «$range_i_ptr» ↦ W64 (jn : Int) ∗ "j" ∷ j_ptr ↦ jv ∗
          "Hr" ∷ hasherLanesRep marshaled t pkSeed lv ∗
          "%Hj" ∷ ⌜jn ≤ 13 ∧ lv.head' = HEAD ∧ ∀ i' < cnt, lv.out'.arr[i']? =
            some (array.mk 16 (ofU8 (climb (4 * k + i') jn)))⌝) $$ [«$range_i» j Hr]
      · iexists 0, _, _
        iframe
        ipureintro; exact ⟨by omega, hhead', hout0⟩
      wp_for CH
      obtain ⟨hjn, hheadj, houtj⟩ := Hj
      have hjz : sint.Z (W64 (jn : Int)) = (jn : Int) := sint_W64_nat _ (by omega)
      by_cases hjl : sint.Z (W64 (jn : Int)) < sint.Z (W64 13)
      · simp only [hjl, _root_.decide_true, ↓reduceIte]
        wp_auto
        have hj13 : jn < 13 := by rw [hjz, show sint.Z (W64 13) = 13 from rfl] at hjl; omega
        ihave HI : iprop(∃ (m : Nat) (iv : w64) (lw : lanes),
            "ri2" ∷ «$range_i_ptr» ↦ W64 (m : Int) ∗ "i" ∷ i_ptr ↦ iv ∗
            "Hr" ∷ hasherLanesRep marshaled t pkSeed lw ∗
            "%Hm" ∷ ⌜m ≤ cnt ∧ lw.head' = HEAD ∧ lw.out' = lv.out' ∧ ∀ i' < m, lw.tail'.arr[i']? =
              some (hTail (4 * k + i') jn)⌝) $$ [«$range_i» i Hr]
        · iexists 0, _, _
          iframe
          ipureintro; exact ⟨by omega, hheadj, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        wp_for HI
        obtain ⟨hmc, hheadm, houtm, htlm⟩ := Hm
        ihave %Hlw := hasherLanesRep_len marshaled t pkSeed lw $$ Hr
        have hmz : sint.Z (W64 (m : Int)) = (m : Int) := sint_W64_nat _ (by omega)
        by_cases hml : sint.Z (W64 (m : Int)) < sint.Z (W64 (cnt : Int))
        · simp only [hml, _root_.decide_true, ↓reduceIte]
          wp_auto
          have hm : m < cnt := by omega
          set fN := 4 * k + m with hfN
          have hfN10 : fN < 10 := by omega
          rw [show W64 ((4 * k : Nat) : Int) + W64 (m : Int) = W64 ((fN : Nat) : Int) by
            apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
            push_cast; omega]
          have hfz : sint.Z (W64 ((fN : Nat) : Int)) = fN := sint_W64_nat _ (by omega)
          have hib : 0 ≤ sint.Z (W64 ((fN : Nat) : Int)) ∧
              sint.Z (W64 ((fN : Nat) : Int)) < 10 := by
            rw [hfz]; omega
          simp only [hib, _root_.and_self, ↓reduceIte]
          rw [hfz]
          have hfD : fN < D.length := by omega
          icases array_acc (V := w32) idx_ptr (fN : Int) _ _ _ (BitVec.ofNat 32 D[fN])
            (by omega) (by simp [List.getElem?_map, List.getElem?_eq_getElem hfD]) $$ Hidx with
            ⟨He, Hidx⟩
          wp_auto
          ihave Hidx := Hidx $$ %_ He
          rw [show ((fN : Int)).toNat = fN from rfl,
            show (array.mk 10 (List.map (fun d => BitVec.ofNat 32 d) D) : GoArray w32 10).arr =
              List.map (fun d => BitVec.ofNat 32 d) D from rfl, ← List.map_set,
            List.set_getElem_self]
          icases hasherLanesRep_out marshaled t pkSeed lw $$ Hr with ⟨Ho, Hrw⟩
          rw [houtm]
          have hib4 : 0 ≤ sint.Z (W64 (m : Int)) ∧ sint.Z (W64 (m : Int)) < 4 := by
            rw [hmz]; omega
          simp only [hib4, _root_.and_self, ↓reduceIte]
          rw [hmz]
          have hlook := houtj m hm
          icases array_acc (V := node) (t.[hasher, go!"lanes"].[lanes, go!"out"]) (m : Int) _ _
            lv.out' _ (by omega) hlook $$ Ho with ⟨Oe, Ow⟩
          wp_auto
          ihave Ho := Ow $$ %_ Oe
          rw [show ((m : Int)).toNat = m from rfl, list_set_lookup_self _ _ _ hlook]
          ihave Hr := Hrw $$ Ho
          rw [show W64 ((fN : Nat) : Int) * W64 224 + (W64 (jn : Int) + W64 1) * W64 16 =
              W64 ((224 * fN + 16 * jn + 16 : Nat) : Int) by
            apply BitVec.eq_of_toNat_eq
            simp only [W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofInt]
            push_cast; omega]
          have hloz := sint_W64_nat (224 * fN + 16 * jn + 16) (by omega)
          have hhiz := sint_W64_nat (224 * fN + 16 * jn + 32) (by omega)
          have hb : 0 ≤ sint.Z (W64 ((224 * fN + 16 * jn + 16 : Nat) : Int)) ∧
              sint.Z (W64 ((224 * fN + 16 * jn + 16 : Nat) : Int)) ≤ sint.Z sig.len ∧
              sint.Z sig.len ≤ sint.Z sig.cap := by
            rw [hloz]; omega
          simp only [hb, _root_.and_self, ↓reduceIte]
          wp_auto
          have hcap : sint.Z (sig.cap - W64 ((224 * fN + 16 * jn + 16 : Nat) : Int)) =
              sint.Z sig.cap - (224 * fN + 16 * jn + 16 : Nat) := by
            rw [← hloz]
            have := hloz
            word
          have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 16) ∧
              sint.Z (W64 16) ≤ sint.Z (sig.cap - W64 ((224 * fN + 16 * jn + 16 : Nat) : Int)) := by
            rw [hcap, show sint.Z (W64 0) = 0 from rfl, show sint.Z (W64 16) = 16 from rfl]
            omega
          simp only [hb2, _root_.and_self, ↓reduceIte]
          rw [slice_slice _ _ _ _ _ (by rw [hloz, show sint.Z (W64 0) = 0 from rfl]; omega)]
          rw [show W64 ((224 * fN + 16 * jn + 16 : Nat) : Int) + W64 0 =
              W64 ((224 * fN + 16 * jn + 16 : Nat) : Int) by simp,
            show W64 ((224 * fN + 16 * jn + 16 : Nat) : Int) + W64 16 =
              W64 ((224 * fN + 16 * jn + 32 : Nat) : Int) by
            apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
            push_cast; omega]
          have hsplit2 := ownSlice_slice (GF := GF) (V := w8)
            (W64 ((224 * fN + 16 * jn + 16 : Nat) : Int))
            (W64 ((224 * fN + 16 * jn + 32 : Nat) : Int)) sig ds (ofU8 s)
            ⟨by omega, by omega, by omega⟩
          rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8]
            at hsplit2
          icases hsplit2.1 $$ Hs with ⟨T1, T2, T3⟩
          have hsibl : (sib fN jn).length = 16 := by
            simp only [hsib, BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
          wp_apply HC _ (ofU8 (sib fN jn)) ds (by simp [ofU8, hsibl]) $$ [T2] as T2
          · iframe
          ihave Hs := hsplit2.2 $$ [T1 T2 T3]
          · iframe
          wp_apply wp_shiftCount_int (W64 (jn : Int))
          · ipureintro; omega
          have hjnat : (W64 (jn : Int)).toNat = jn := by
            simp only [W64, BitVec.toNat_ofInt]; omega
          have hbit := bit_u32 (W32 ((fN : Nat) : Int) <<< W64 13 + BitVec.ofNat 32 D[fN])
            (W64 (jn : Int))
          rw [hleafAll fN hfD, hjnat] at hbit
          have hcl : (climb fN jn).length = 16 := climb_length fN jn
          by_cases hbt : (leafN fN >>> jn) % 2 = 1
          on_goal 1 =>
            rw [decide_eq_true (hbit.2 hbt)]
            wp_auto
            have hXY : sib fN jn ++ climb fN jn = hpair fN jn := by
              simp only [hhpair, hbt, ↓reduceIte]
            generalize sib fN jn = X at hXY hsibl ⊢
            generalize climb fN jn = Y at hXY hcl ⊢
            have hXl := hsibl
            have hYl := hcl
          on_goal 2 =>
            rw [decide_eq_false (mt hbit.1 hbt)]
            wp_auto
            have hXY : climb fN jn ++ sib fN jn = hpair fN jn := by
              simp only [hhpair, hbt, ↓reduceIte]
            generalize climb fN jn = X at hXY hcl ⊢
            generalize sib fN jn = Y at hXY hsibl ⊢
            have hXl := hcl
            have hYl := hsibl
          all_goals
            rw [show W64 (jn : Int) + W64 1 = W64 ((jn + 1 : Nat) : Int) by
              apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
              push_cast; omega]
            have hj1 := sint_W64_nat (jn + 1) (by omega)
            wp_apply wp_shiftCount_int (W64 ((jn + 1 : Nat) : Int))
            · ipureintro; omega
            wp_apply wpLanesSetRep K marshaled t pkSeed lw m (by omega) _ _ left_ptr X (DFrac.own 1)
              right_ptr Y (DFrac.own 1) hXl hYl $$ [Hr left right] as ⟨Hr, left, right⟩
            · iframe
            have hw2 : (W16 (sint.Z (W64 ((jn + 1 : Nat) : Int)))).toNat = jn + 1 := by
              rw [hj1]; simp only [W16, BitVec.toNat_ofInt]; omega
            have hw3 : ((W32 ((fN : Nat) : Int) <<< W64 13 + BitVec.ofNat 32 D[fN]) >>>
                W64 ((jn + 1 : Nat) : Int)).toNat = leafN fN >>> (jn + 1) := by
              rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hleafAll fN hfD]
              congr 1; simp only [W64, BitVec.toNat_ofInt]; omega
            rw [hw2, hw3, List.append_assoc _ X Y, hXY]
            wp_for_post
            rw [show W64 (m : Int) + W64 1 = W64 (((m + 1 : Nat)) : Int) by
              apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
              push_cast; omega]
            iframe
            iexists m + 1, W64 (m : Int), _
            iframe
            ipureintro
            refine ⟨by omega, hheadm, houtm, ?_⟩
            intro i' hi'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
            · rw [List.getElem?_set_ne (by omega)]; exact htlm i' hi'
            · rw [List.getElem?_set_self (by omega)]
        · simp only [hml, decide_false, Bool.false_eq_true, ↓reduceIte]
          wp_auto
          have hmc' : m = cnt := by omega
          rw [hmc'] at htlm
          wp_apply wpCompressRep marshaled H t pkSeed lw cnt hcnt4 $$ [Hpkg Hr] as Hr
          · iframe
          have hstep : ∀ i' < cnt, (compressLanes pre lw cnt).out'.arr[i']? =
              some (array.mk 16 (ofU8 (climb (4 * k + i') (jn + 1)))) := by
            intro i' hi'
            obtain ⟨hti1, hti2⟩ := List.getElem?_eq_some_iff.mp (htlm i' hi')
            simp only [compressLanes]
            rw [List.getElem?_eq_getElem (by simp [compressOuts]; omega),
              compressOuts_getElem pre lw cnt i' hi' (by omega), hti2, hheadm]
            congr 1
            apply node_ext
            rw [hHEADarr, climb_succ _ _ hj13]
            have hpl := hpair_length (4 * k + i') jn (by omega) hj13
            have := compressLane_hashH pkSeed hpk layer.toNat tree.toNat
              BtcLean.Shrincs.slForsTree keypair.toNat (jn + 1) (leafN (4 * k + i') >>> (jn + 1))
              ((hpair (4 * k + i') jn).take 16) ((hpair (4 * k + i') jn).drop 16) (by omega)
              (by simp [hpl]) (by simp [hpl]) (parent (jn + 1) (leafN (4 * k + i') >>> (jn + 1)))
              rfl
            rw [List.take_append_drop] at this
            rw [← this]
            simp only [hhTail, hpre, List.append_assoc, List.take_append_drop]
          wp_for_post
          rw [show W64 (jn : Int) + W64 1 = W64 (((jn + 1 : Nat)) : Int) by
            apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
            push_cast; omega]
          iframe
          iexists jn + 1, W64 (jn : Int), _
          iframe
          ipureintro
          exact ⟨by omega, hheadm, hstep⟩
      · simp only [hjl, decide_false, Bool.false_eq_true, ↓reduceIte]
        wp_auto
        have hj13 : jn = 13 := by
          rw [hjz, show sint.Z (W64 13) = 13 from rfl] at hjl; omega
        rw [hj13] at houtj
        have h4k : min (4 * k) 10 = 4 * k := by omega
        rw [h4k]
        ihave CP : iprop(∃ (m : Nat) (iv : w64),
            "rc" ∷ «$range_i_ptr» ↦ W64 (m : Int) ∗ "i" ∷ i_ptr ↦ iv ∗
            "roots" ∷ roots_ptr ↦ (array.mk 160
              (ofU8 (BtcLean.Shrincs.concat ((List.range (4 * k + m)).map root)) ++
                List.replicate (160 - 16 * (4 * k + m)) (W8 0)) : GoArray w8 160) ∗
            "%Hm" ∷ ⌜m ≤ cnt⌝) $$ [«$range_i» i roots]
        · iexists 0, _
          iframe
          ipureintro; omega
        wp_for CP
        have hmz : sint.Z (W64 (m : Int)) = (m : Int) := sint_W64_nat _ (by omega)
        have hcz : sint.Z (W64 (cnt : Int)) = (cnt : Int) := sint_W64_nat _ (by omega)
        by_cases hml : sint.Z (W64 (m : Int)) < sint.Z (W64 (cnt : Int))
        · simp only [hml, _root_.decide_true, ↓reduceIte]
          wp_auto
          have hm : m < cnt := by omega
          set fN := 4 * k + m with hfN
          have hfN10 : fN < 10 := by omega
          rw [show (W64 ((4 * k : Nat) : Int) + W64 (m : Int)) * W64 16 =
              W64 ((16 * fN : Nat) : Int) by
            apply BitVec.eq_of_toNat_eq
            simp only [W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofInt]
            push_cast; omega]
          have hlo := sint_W64_nat (16 * fN) (by omega)
          have hb : 0 ≤ sint.Z (W64 ((16 * fN : Nat) : Int)) ∧
              sint.Z (W64 ((16 * fN : Nat) : Int)) ≤ sint.Z (W64 160) ∧
              sint.Z (W64 160) ≤ 160 := by
            rw [hlo, show sint.Z (W64 160) = 160 from rfl]; omega
          simp only [hb, _root_.and_self, ↓reduceIte]
          wp_auto
          icases hasherLanesRep_out marshaled t pkSeed lv $$ Hr with ⟨Ho, Hrw⟩
          have hib4 : 0 ≤ sint.Z (W64 (m : Int)) ∧ sint.Z (W64 (m : Int)) < 4 := by
            rw [hmz]; omega
          simp only [hib4, _root_.and_self, ↓reduceIte]
          rw [hmz]
          have hlook := houtj m hm
          icases array_acc (V := node) (t.[hasher, go!"lanes"].[lanes, go!"out"]) (m : Int) _ _
            lv.out' _ (by omega) hlook $$ Ho with ⟨Oe, Ow⟩
          wp_auto
          have hroot13 : climb (4 * k + m) 13 = root fN := (root_climb fN).symm
          have hPl : ((List.range fN).map root).length = fN := by simp
          have hPr : ∀ p ∈ (List.range fN).map root, p.length = 16 := by
            intro p hp
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
            exact root_length a
          have hBl : (ofU8 (BtcLean.Shrincs.concat ((List.range fN).map root)) ++
              List.replicate (160 - 16 * fN) (W8 0)).length = 160 := by
            simp only [List.length_append, List.length_replicate, ofU8, List.length_map,
              BtcLean.Shrincs.concat_length_of_forall hPr, List.length_range]
            omega
          wp_apply wpCopyArrayInto roots_ptr 160 (16 * fN) _
            (arrayIndexRef (GoArray w8 16) (m : Int)
              t.[hasher, go!"lanes"].[lanes, go!"out"]) 16 (ofU8 (climb (4 * k + m) 13))
            (DFrac.own 1) hBl (by simp [ofU8, climb_length]) (by omega) (by norm_num)
            $$ [roots Oe] as %_ ⟨roots, Oe⟩
          · iframe
          ihave Ho := Ow $$ %_ Oe
          rw [show ((m : Int)).toNat = m from rfl, list_set_lookup_self _ _ _ hlook]
          ihave Hr := Hrw $$ Ho
          rw [hroot13]
          rw [tips_step 160 _ hPr (root fN) fN (by omega) hPl,
            show (List.range fN).map root ++ [root fN] = (List.range (fN + 1)).map root by
              rw [List.range_succ, List.map_append, List.map_singleton]]
          wp_for_post
          iframe
          iexists m + 1, W64 (m : Int)
          rw [show W64 (m : Int) + W64 1 = W64 (((m + 1 : Nat)) : Int) by
            apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
            push_cast; omega, show fN + 1 = 4 * k + (m + 1) by omega]
          iframe
          ipureintro; omega
        · simp only [hml, decide_false, Bool.false_eq_true, ↓reduceIte]
          wp_for_post
          have hmc' : 4 * k + m = min (4 * (k + 1)) 10 := by omega
          rw [hmc', show W64 ((4 * k : Nat) : Int) + W64 4 = W64 ((4 * (k + 1) : Nat) : Int) by
            apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
            push_cast; omega]
          iframe
          iexists k + 1, lv
          iframe
          ipureintro
          exact ⟨by omega, hheadj⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hk3' : k = 3 := by
      rw [hbz, show sint.Z (W64 10) = 10 from rfl] at hlt; omega
    ihave Hr := hasherLanesRep_rep marshaled t pkSeed lv $$ Hr
    wp_apply wpForsRootsAddr K layer tree keypair
    rw [hk3', show min (4 * 3) 10 = 10 from rfl, show 160 - 16 * 10 = 0 from rfl,
      List.replicate_zero, List.append_nil]
    have hPall : ∀ p ∈ (List.range 10).map root, p.length = 16 := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, -, rfl⟩
      exact root_length i
    set T := BtcLean.Shrincs.concat ((List.range 10).map root) with hT
    have hTlen : T.length = 160 := by
      rw [hT, BtcLean.Shrincs.concat_length_of_forall hPall]; simp
    have hTo : (ofU8 T).length = 160 := by simp [ofU8, hTlen]
    have wt := array_window (V := w8) (GF := GF) roots_ptr 160 0 160 (ofU8 T)
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
      List.nil_append] at wt
    rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
    icases wt $$ roots with ⟨Hts, Htw⟩
    rw [List.take_of_length_le (by omega : (ofU8 T).length ≤ 160)]
    wp_apply wpTweakRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) _ T (DFrac.own 1)
      (by omega) $$ [Hr adrs Hts] as ⟨Hr, Ha, Hts⟩
    · iframe
    have hspec : (BtcLean.Sha256.sha256 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++
        (BtcLean.Shrincs.Address.forsRoots layer.toNat tree.toNat keypair.toNat).toBytes ++
          T)).take 16 =
        BtcLean.Shrincs.forsPubkeyFromSig s dg pkSeed layer.toNat tree.toNat keypair.toNat := by
      rw [forsPubkeyFromSig_eq]; rfl
    rw [hspec]
    iapply HΦ
    iframe

end
end ShrincsGo
end Perennial

