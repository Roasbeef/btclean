import Shrincs.WotsKeygen

/-!
  # WOTS signing

  `wotsTWSign` and `wotsCSign` derive each chain's secret start with `prf`,
  run the chain to the step the message selects, and append the chain
  values to the signature slice. `wotsCSign` first grinds a counter with
  `wotsCGrind`, which tries the counters `0, 1, ...` below `2 ^ 16` until
  one gives 32 digits summing to 240. This module proves the three against
  the spec's `wotsTwSign`, `wotsCGrindToConstantSum` and `wotsCSign`.

  Both signing methods read the zero positions from the package's
  `chainStarts` array. They use `wpChainSecrets` for the initial nodes and
  `wpWotsChains` for the steps selected by the digits. WOTS+C gets its
  structure and seed from a single `leafSecret`.

  The signature slice is owned with its capacity (`ownSliceCap`), since
  `append` may write past its length or move it; the triples return the new
  slice holding the old bytes followed by the spec's signature.

  The grinding error is the package global `ErrGrindExhausted`, whose value
  the untranslated package initializer sets; the triples take its value
  `eG` as a parameter, and `wotsCSign` needs it non-nil, as `errors.New`
  guarantees, because Go tests `err != nil`.

  Checked claims:
  - `wpAppendNode`: `append(sl, x[:]...)` appends the 16 bytes of `x`.
  - `wpWotsTWSign`: the appended bytes are `wotsTwSign msg sk pkSeed layer
    tree keypair`.
  - `wpWotsCGrind`: the result is the spec's grinding result: the counter
    and its digits when one is found, and `(0, zeros, eG)` otherwise.
  - `wotsCGrind_found`, `wotsCGrind_notFound`: the spec's search over
    `0, ..., 2 ^ 16 - 1` in the two outcomes the loop reaches.
  - `wpWotsCSign`: Go returns the extended slice and nil exactly when the
    spec's `wotsCSign` succeeds, with the spec's bytes appended, and
    `(nil, eG)` when it fails.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The predicate the grinding loop tests: counter `k`'s digits sum to 240, as
`some (k, digits)`. -/
def grindStep (pkSeed dg : List UInt8) (height index k : Nat) : Option (Nat × List Nat) :=
  if (wotsCDigits pkSeed dg height index k).sum = 240 then
    some (k, wotsCDigits pkSeed dg height index k) else none

/-- If `g` rejects every number below `c < n` and accepts `c` with `v`, the
first value `g` accepts in `0, ..., n - 1` is `v`. -/
theorem findSome_range_eq {α : Type} (g : Nat → Option α) (n c : Nat) (v : α) (hc : c < n)
    (hlt : ∀ k < c, g k = none) (hv : g c = some v) : (List.range n).findSome? g = some v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = c + (m + 1) := ⟨n - c - 1, by omega⟩
  rw [List.range_add, List.findSome?_append,
    (List.findSome?_eq_none_iff.mpr (fun k hk => hlt k (List.mem_range.mp hk))),
    Option.none_or, List.range_succ_eq_map, List.map_cons, List.findSome?_cons]
  simp [hv]

/-- If `g` rejects every number below `n`, it accepts none of `0, ..., n - 1`. -/
theorem findSome_range_none {α : Type} (g : Nat → Option α) (n : Nat)
    (hlt : ∀ k < n, g k = none) : (List.range n).findSome? g = none :=
  List.findSome?_eq_none_iff.mpr (fun k hk => hlt k (List.mem_range.mp hk))

/-- The spec's grinding digits for counter `k` are `wotsCDigits`. -/
theorem digits_eq (pkSeed dg : List UInt8) (height index k : Nat) :
    BtcLean.Shrincs.base2b (BtcLean.Shrincs.hGrind pkSeed (.wotsCGrind height index) dg k)
      BtcLean.Shrincs.wotsCChainBits BtcLean.Shrincs.wotsCChainCount =
      wotsCDigits pkSeed dg height index k := by
  have h1 : BtcLean.Shrincs.wotsCChainCount = 32 := by decide
  rw [h1]; rfl

/-- The spec's grinding test for counter `k` is `grindStep`. -/
theorem grindStep_eq (pkSeed dg : List UInt8) (height index k : Nat) :
    (let indexes := BtcLean.Shrincs.base2b (BtcLean.Shrincs.hGrind pkSeed
      (.wotsCGrind height index) dg k) BtcLean.Shrincs.wotsCChainBits
      BtcLean.Shrincs.wotsCChainCount
    if indexes.sum = BtcLean.Shrincs.wotsCConstantSum then some (k, indexes) else none) =
      grindStep pkSeed dg height index k := by
  have h2 : BtcLean.Shrincs.wotsCConstantSum = 240 := by decide
  dsimp only
  rw [digits_eq, h2]
  rfl

/-- If every counter below `c < 2 ^ 16` fails and `c` succeeds with `v`, the
spec's grinding search returns `v`. -/
theorem wotsCGrind_found (pkSeed dg : List UInt8) (height index c : Nat) (v) (hc : c < 65536)
    (hlt : ∀ k < c, grindStep pkSeed dg height index k = none)
    (hv : grindStep pkSeed dg height index c = some v) :
    BtcLean.Shrincs.wotsCGrindToConstantSum pkSeed dg height index = .ok v := by
  unfold BtcLean.Shrincs.wotsCGrindToConstantSum
  dsimp only
  rw [findSome_range_eq _ _ c v (by norm_num; omega)
    (fun k hk => by rw [grindStep_eq]; exact hlt k hk) (by rw [grindStep_eq]; exact hv)]

/-- If every counter below `2 ^ 16` fails, the spec's grinding search reports
`wotsCGrindExhausted`. -/
theorem wotsCGrind_notFound (pkSeed dg : List UInt8) (height index : Nat)
    (hlt : ∀ k < 65536, grindStep pkSeed dg height index k = none) :
    BtcLean.Shrincs.wotsCGrindToConstantSum pkSeed dg height index =
      .error .wotsCGrindExhausted := by
  unfold BtcLean.Shrincs.wotsCGrindToConstantSum
  dsimp only
  rw [findSome_range_none _ _
    (fun k hk => by rw [grindStep_eq]; exact hlt k (by norm_num at hk; omega))]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `append(sl, x[:]...)` for a 16-byte array `x` holding `n` appends `n` to
the bytes `bs` of `sl` and gives `x` back. -/
theorem wpAppendNode (sl : GoSlice) (bs : List UInt8) (x : Loc) (n : List UInt8) (dx : DFrac)
    (hn : n.length = 16) :
    {{ (sl ↦* ofU8 bs ∗ ownSliceCap w8 sl (DFrac.own 1) ∗
        x ↦{dx} (array.mk 16 (ofU8 n) : GoArray w8 16) : IProp GF) }}
      (App (App (Val #(functions go.append [go.byte.SliceType])) (Val #sl))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) x) (W64 16 - W64 0)
          (W64 16 - W64 0))))
    {{ (s' : GoSlice), RET #s'; s' ↦* ofU8 (bs ++ n) ∗ ownSliceCap w8 s' (DFrac.own 1) ∗
        x ↦{dx} (array.mk 16 (ofU8 n) : GoArray w8 16) }} := by
  iintro %Φ ⟨Hs, Hcap, Hx⟩ HΦ
  have hn' : (ofU8 n).length = 16 := by simp [ofU8, hn]
  have wl := array_window (V := w8) (GF := GF) x 16 0 16 (ofU8 n) dx (by omega) le_rfl
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wl
  rw [show sint.Z (W64 0) = 0 from rfl]
  icases wl $$ Hx with ⟨Hxs, Hxw⟩
  rw [List.take_of_length_le (l := ofU8 n) (by omega)]
  wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [Hs Hcap Hxs] as %s' ⟨Hs, Hcap, Hxs⟩
  · iframe
  ihave Hx := Hxw $$ %_ %hn' Hxs
  rw [List.drop_of_length_le (l := ofU8 n) (by omega), List.append_nil]
  iapply HΦ
  rw [show ofU8 (bs ++ n) = ofU8 bs ++ ofU8 n from List.map_append ..]
  iframe

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
private theorem wotsStops (ds : List Nat) (n : Nat) (hlen : ds.length = n)
    (hlt : ∀ d ∈ ds, d < 16) (i : Nat) (hi : i < n) :
    ((ds.map (fun d => BitVec.ofNat 32 d)).getD i 0).toNat = ds.getD i 0 ∧
      ds.getD i 0 ≤ 15 := by
  have hi' : i < ds.length := by omega
  have := hlt _ (List.getElem_mem hi')
  rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map,
    List.getD_eq_getElem _ _ hi', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

private theorem wpWotsTWWithAppend (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc)
    (pkSeed : List UInt8) (sig : GoSlice) (msg : Loc) (m : List UInt8)
    (dm : DFrac) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (layer : w8) (tree : w64) (keypair : w32) (hm : m.length = 16) (hsk : sk.length = 16)
    (R : IProp GF) (S : GoSlice → IProp GF)
    (ha : ∀ x : GoSlice,
      {{ (R ∗ x ↦* ofU8 (BtcLean.Shrincs.wotsTwSign m sk pkSeed layer.toNat tree.toNat
            keypair.toNat) : IProp GF) }}
        (App (App (Val #(functions go.append [go.byte.SliceType])) (Val #sig)) (Val #x))
      {{ (s' : GoSlice), RET #s'; S s' }}) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainStartsState ∗ R ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWSign"))
        (Val #sig)) (Val #msg)) (Val #skSeed)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ (s' : GoSlice), RET #s'; S s' ∗
        hasherRep marshaled t pkSeed ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, #Hstart, Hs, Hm, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsTWIndexes K msg (ofU8 m) dm (by simp [ofU8, hm]) $$ [Hm] as Hm
  · iframe
  rw [TxscriptCrypto.toU8_ofU8]
  set I := BtcLean.Shrincs.wotsTwMessageToIndexes m with hI
  have hIlen : I.length = 35 := wotsTwMessageToIndexes_length m
  set f := fun i => BtcLean.Shrincs.wotsTwChainIter
    (BtcLean.Shrincs.prf pkSeed sk (.wotsTwPrf layer.toNat tree.toNat keypair.toNat i)) 0
    (I.getD i 0) pkSeed layer.toNat tree.toNat keypair.toNat i with hf
  have hIlt : ∀ d ∈ I, d < 16 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    have h := BtcLean.Shrincs.wotsTwMessageToIndexes_getD_le m i
    rw [← hI, List.getD_eq_getElem _ _ hi,
      show 2 ^ BtcLean.Shrincs.wotsTwChainBits - 1 = 15 from by decide] at h
    omega
  wp_apply wpWotsTWPRFAddr K layer tree keypair (W32 0)
  rw [show zero_val (GoArray w8 560) = array.mk 560 (List.replicate 560 (W8 0)) from rfl]
  have wt := array_window (V := w8) (GF := GF) x_ptr 560 0 560
    (List.replicate 560 (W8 0)) (DFrac.own 1) (by omega) le_rfl (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.nil_append,
    List.take_replicate, List.drop_replicate, Nat.zero_min, Nat.min_self, Nat.sub_self,
    List.replicate_zero, List.append_nil] at wt
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases wt $$ x with ⟨Hxs, Hxw⟩
  wp_apply wpChainSecrets marshaled H t pkSeed prfAdrs_ptr layer.toNat tree.toNat
    BtcLean.Shrincs.slWotsTwPrf keypair.toNat (DFrac.own 1)
    (BtcLean.Shrincs.Address.wotsTwPrf layer.toNat tree.toNat keypair.toNat)
    (fun _ => rfl) skSeed sk dk hsk _ 35 (by decide)
    $$ [Hr prfAdrs Hsk Hxs] as ⟨Hr, -, Hsk, Hxs⟩
  · iframe
  wp_apply wpWotsTWHashAddr K layer tree keypair (W32 0) (W32 0)
  have ws := array_window (V := w32) (GF := GF) (globalAddr chainStarts) 35 0 35
    (List.replicate 35 (W32 0)) DfracDiscarded (by omega) (by omega) (by norm_num)
  have we := array_window (V := w32) (GF := GF) idx_ptr 35 0 35
    (I.map (fun d => BitVec.ofNat 32 d)) (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero,
    List.take_replicate, show min 35 35 = 35 from rfl] at ws we
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases ws $$ Hstart with ⟨Hfs, -⟩
  icases we $$ idx with ⟨Hts, -⟩
  rw [List.take_of_length_le (by simp [hIlen] :
    (I.map (fun d => BitVec.ofNat 32 d)).length ≤ 35)]
  wp_apply wpWotsChains marshaled H HP t pkSeed adrs_ptr layer.toNat tree.toNat
    BtcLean.Shrincs.slWotsTwHash keypair.toNat
    (BtcLean.Shrincs.Address.wotsTwHash layer.toNat tree.toNat keypair.toNat)
    (fun _ _ => rfl) sk (BtcLean.Shrincs.Address.wotsTwPrf layer.toNat tree.toNat keypair.toNat)
    _ _ _ (I.map (fun d => BitVec.ofNat 32 d)) (DFrac.own 1) 35 (fun i => I.getD i 0)
    (by omega) (by simp [hIlen]) (wotsStops I 35 hIlen hIlt)
    $$ [Hr adrs Hxs Hfs Hts] as ⟨Hr, Hxs, -⟩
  · iframe
    iexact Hfs
  have hspec : BtcLean.Shrincs.wotsTwSign m sk pkSeed layer.toNat tree.toNat keypair.toNat =
      BtcLean.Shrincs.concat ((List.range 35).map f) := by
    rw [hf, hI]; rfl
  rw [hspec] at ha
  wp_apply ha _ $$ [Hs Hxs] as %s' Hs
  · iframe
  iapply HΦ
  iframe

/-- **`wotsTWSign` is the spec's WOTS-TW signing.** On a hasher keyed to
`pkSeed`, `t.wotsTWSign(sig, msg, skSeed, layer, tree, keypair)` for a slice
holding `bs`, a 16-byte message `m` and a 16-byte secret seed `sk` returns a
slice holding `bs ++ wotsTwSign m sk pkSeed layer tree keypair`, and gives the
hasher, the message and the seed back. -/
theorem wpWotsTWSign (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc)
    (pkSeed : List UInt8) (sig : GoSlice) (bs : List UInt8) (msg : Loc) (m : List UInt8)
    (dm : DFrac) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (layer : w8) (tree : w64) (keypair : w32) (hm : m.length = 16) (hsk : sk.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainStartsState ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWSign"))
        (Val #sig)) (Val #msg)) (Val #skSeed)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ (s' : GoSlice), RET #s'; s' ↦* ofU8 (bs ++ BtcLean.Shrincs.wotsTwSign m sk pkSeed
          layer.toNat tree.toNat keypair.toNat) ∗ ownSliceCap w8 s' (DFrac.own 1) ∗
        hasherRep marshaled t pkSeed ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  iintro %Φ ⟨#Hpkg, Hr, #Hstart, Hs, Hcap, Hm, Hsk⟩ HΦ
  have hw := wpWotsTWWithAppend (GF := GF) marshaled H HP t pkSeed sig msg m dm skSeed sk dk
    layer tree keypair hm hsk iprop(sig ↦* ofU8 bs ∗ ownSliceCap w8 sig (DFrac.own 1))
    (fun s' => iprop(s' ↦* ofU8 (bs ++ BtcLean.Shrincs.wotsTwSign m sk pkSeed
      layer.toNat tree.toNat keypair.toNat) ∗ ownSliceCap w8 s' (DFrac.own 1))) (by
      intro x
      iintro %Ψ ⟨⟨Hs, Hcap⟩, Hx⟩ HΨ
      wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [Hs Hcap Hx] as %s' ⟨Hs, Hcap, -⟩
      · iframe
      rw [← List.map_append]
      iapply HΨ; iframe)
  wp_apply hw $$ [Hr Hs Hcap Hm Hsk] as %s' ⟨⟨Hs, Hcap⟩, Hr, Hm, Hsk⟩
  · iframe; iexact Hstart
  iapply HΦ
  iframe

/-- Signing into an empty prefix of a layer overwrites its first 560 bytes. -/
theorem wpWotsTWSignAt (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc)
    (pkSeed : List UInt8) (sig : GoSlice) (bs : List w8) (msg : Loc) (m : List UInt8)
    (dm : DFrac) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (layer : w8) (tree : w64) (keypair : w32) (hm : m.length = 16) (hsk : sk.length = 16)
    (hbs : bs.length = 560) (hcap : 560 ≤ sint.Z sig.cap) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainStartsState ∗
        slice.slice sig w8 (W64 0) (W64 560) ↦* bs ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWSign"))
        (Val #(slice.slice sig w8 (W64 0) (W64 0)))) (Val #msg))
          (Val #skSeed)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ (s' : GoSlice), RET #s';
        slice.slice sig w8 (W64 0) (W64 560) ↦*
          ofU8 (BtcLean.Shrincs.wotsTwSign m sk pkSeed layer.toNat tree.toNat keypair.toNat) ∗
        hasherRep marshaled t pkSeed ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  apply wpWotsTWWithAppend marshaled H HP t pkSeed _ msg m dm skSeed sk dk layer tree keypair hm
    hsk _ (fun _ => iprop(slice.slice sig w8 (W64 0) (W64 560) ↦*
      ofU8 (BtcLean.Shrincs.wotsTwSign m sk pkSeed layer.toNat tree.toNat keypair.toNat)))
  intro x
  iintro %Φ ⟨Hs, Hx⟩ HΦ
  set B := ofU8 (BtcLean.Shrincs.wotsTwSign m sk pkSeed layer.toNat tree.toNat keypair.toNat)
    with hB
  have hb : B.length = 560 := by
    rw [hB, ofU8, List.length_map, BtcLean.Shrincs.wotsTwSign_length]; rfl
  ihave %Hlen := ownSlice_len _ _ _ $$ Hx
  have hx : x.len = W64 560 := by
    have hl : B.length = (sint.Z x.len).toNat := Hlen.1
    word
  iapply wp_slice_append_fits (st := go.byte.SliceType) (t := go.byte) (V := w8)
    (slice.slice sig w8 (W64 0) (W64 0)) x _ ⟨by change 0 ≤ sint.Z (W64 0); decide, Hlen.2⟩
    (by simp only [slice.slice, hx]; word)
  have e : slice.slice (slice.slice sig w8 (W64 0) (W64 0)) w8
      (slice.slice sig w8 (W64 0) (W64 0)).len
      ((slice.slice sig w8 (W64 0) (W64 0)).len + x.len) =
      slice.slice sig w8 (W64 0) (W64 560) := by
    simp only [slice.slice, sliceIndexRef, hx, show W64 0 - W64 0 = W64 0 from rfl,
      show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
    congr 1; simp
  rw [e]
  wp_apply wp_slice_copy_int (V := w8) _ _ _ _ _ $$ [Hs Hx] as %r ⟨-, Hs, -⟩
  · iframe
  isplitl []
  · ipureintro; exact isPanic_intoVal _
  imodintro
  rw [List.take_of_length_le (by omega : B.length ≤ bs.length),
    List.drop_of_length_le (by omega : bs.length ≤ B.length), List.append_nil]
  iapply HΦ
  iframe

/-- **`wotsCGrind` is the spec's grinding search.** On a hasher keyed to
`pkSeed`, `t.wotsCGrind(digest, height, index)` for a 32-byte digest `dg`
returns the counter and its 32 digits with a nil error when
`wotsCGrindToConstantSum pkSeed dg height index` finds them, and
`(0, zeros, eG)` when it reports exhaustion, where `eG` is the value of
`ErrGrindExhausted`. -/
theorem wpWotsCGrind (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (digest : Loc) (dg : List UInt8) (dd : DFrac) (height : w8) (index : w64)
    (eG : GoInterface) (hdg : dg.length = 32) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCGrind"))
        (Val #digest)) (Val #height)) (Val #index))
    {{ RET (match BtcLean.Shrincs.wotsCGrindToConstantSum pkSeed dg height.toNat index.toNat with
          | .ok (c, ds) => PairV (PairV #(BitVec.ofNat 16 c)
              #(array.mk 32 (ds.map (fun d => BitVec.ofNat 32 d)) : GoArray w32 32))
              #interface.nil
          | .error _ => PairV (PairV #(W16 0) #(zero_val (GoArray w32 32))) #eG);
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, Hd, #Hg⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  ihave IH : iprop(∃ (ri c : w64),
      "ri" ∷ «$range_i_ptr» ↦ ri ∗ "counter" ∷ counter_ptr ↦ c ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "Hd" ∷ digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
      "%Hri" ∷ ⌜0 ≤ sint.Z ri ∧ sint.Z ri ≤ 65536 ∧
        ∀ k < (sint.Z ri).toNat, grindStep pkSeed dg height.toNat index.toNat k = none⌝)
      $$ [«$range_i» counter Hr Hd]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨by decide, by decide, fun k hk => ?_⟩
    rw [show sint.Z (zero_val w64) = 0 from rfl] at hk
    omega
  wp_for IH
  by_cases hlt : sint.Z ri < sint.Z (W64 65536)
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply wpWotsCMapDigest marshaled H t pkSeed digest dg dd height index _ hdg
      $$ [Hr Hd] as ⟨Hr, Hd⟩
    · iframe
    have h65 : sint.Z (W64 65536) = 65536 := rfl
    rw [h65] at hlt
    have hc : (W16 (sint.Z ri)).toNat = (sint.Z ri).toNat := by
      simp only [W16, BitVec.toNat_ofInt]; omega
    rw [hc]
    set c := (sint.Z ri).toNat with hcdef
    by_cases hs : (wotsCDigits pkSeed dg height.toNat index.toNat c).sum = 240
    · simp only [hs, _root_.decide_true]
      wp_auto
      have hspec := wotsCGrind_found pkSeed dg height.toNat index.toNat c
        (c, wotsCDigits pkSeed dg height.toNat index.toNat c) (by omega) Hri.2.2
        (by simp only [grindStep, hs, ↓reduceIte])
      rw [hspec]
      dsimp only
      have hw : BitVec.ofNat 16 c = W16 (sint.Z ri) := by
        apply BitVec.eq_of_toNat_eq; rw [hc]; simp only [BitVec.toNat_ofNat]; omega
      rw [hw]
      wp_for_post
      iapply HΦ
      iframe
    · simp only [hs, decide_false]
      wp_auto
      wp_for_post
      iframe
      iexists (ri + W64 1), ri
      iframe
      ipureintro
      have h1 : sint.Z (ri + W64 1) = sint.Z ri + 1 := by
        have := Hri.1; word
      rw [h1]
      refine ⟨by omega, by omega, fun k hk => ?_⟩
      by_cases hkc : k < c
      · exact Hri.2.2 k hkc
      · have : k = c := by omega
        subst this
        simp only [grindStep, hs, ↓reduceIte]
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hri : sint.Z ri = 65536 := by
    have h65 : sint.Z (W64 65536) = 65536 := rfl
    rw [h65] at hlt
    omega
  have hspec := wotsCGrind_notFound pkSeed dg height.toNat index.toNat (fun k hk =>
    Hri.2.2 k (by rw [hri]; omega))
  rw [hspec]
  iapply HΦ
  iframe

/-- `wpWotsCGrind` when the spec's search finds counter `c` with digits `ds`. -/
theorem wpWotsCGrind_ok (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (digest : Loc) (dg : List UInt8) (dd : DFrac) (height : w8) (index : w64)
    (eG : GoInterface) (hdg : dg.length = 32) (c : Nat) (ds : List Nat)
    (h : BtcLean.Shrincs.wotsCGrindToConstantSum pkSeed dg height.toNat index.toNat =
      .ok (c, ds)) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCGrind"))
        (Val #digest)) (Val #height)) (Val #index))
    {{ RET PairV (PairV #(BitVec.ofNat 16 c)
          #(array.mk 32 (ds.map (fun d => BitVec.ofNat 32 d)) : GoArray w32 32)) #interface.nil;
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) }} := by
  have := wpWotsCGrind marshaled H t pkSeed digest dg dd height index eG hdg
  rw [h] at this
  exact this

/-- `wpWotsCGrind` when the spec's search finds no counter. -/
theorem wpWotsCGrind_error (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (digest : Loc) (dg : List UInt8) (dd : DFrac) (height : w8) (index : w64)
    (eG : GoInterface) (hdg : dg.length = 32) (err : BtcLean.Shrincs.ShrincsError)
    (h : BtcLean.Shrincs.wotsCGrindToConstantSum pkSeed dg height.toNat index.toNat =
      .error err) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCGrind"))
        (Val #digest)) (Val #height)) (Val #index))
    {{ RET PairV (PairV #(W16 0) #(zero_val (GoArray w32 32))) #eG;
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) }} := by
  have := wpWotsCGrind marshaled H t pkSeed digest dg dd height index eG hdg
  rw [h] at this
  exact this

/-- **`wotsCSign` is the spec's WOTS+C signing.** On a hasher keyed to
`pkSeed`, `t.wotsCSign(sig, digest, ls, height, index)` for a slice
holding `bs`, a 32-byte digest and a 16-byte secret seed returns a slice
holding `bs ++ x` and a nil error when `wotsCSign dg sk pkSeed height index
(shape = 1) depth` is `.ok x`, and `(nil, eG)` with the original slice
untouched when it fails. `eG`, the value of `ErrGrindExhausted`, must be
non-nil. -/
theorem wpWotsCSign (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc) (pkSeed : List UInt8)
    (sig : GoSlice) (bs : List UInt8) (digest : Loc) (dg : List UInt8) (dd : DFrac)
    (ls : Loc) (sk : List UInt8) (dk : DFrac) (height : w8) (index : w64) (st : Structure)
    (eG : GoInterface) (heG : eG ≠ interface.nil) (hdg : dg.length = 32) (hsk : sk.length = 16)
    (hshape : st.Shape' = W8 0 ∨ st.Shape' = W8 1) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainStartsState ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        ls ↦{dk} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCSign"))
        (Val #sig)) (Val #digest)) (Val #ls)) (Val #height)) (Val #index))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) ∗
        ls ↦{dk} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        match BtcLean.Shrincs.wotsCSign dg sk pkSeed height.toNat index.toNat
            (decide (st.Shape' = W8 1)) st.Depth'.toNat with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 (bs ++ x) ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ ∗ sig ↦* ofU8 bs ∗
            ownSliceCap w8 sig (DFrac.own 1) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := K.structure_type; have := K.shape_type; have := K.leafSecret_type
  iintro %Φ ⟨#Hpkg, Hr, #Hstart, Hs, Hcap, Hd, Hsk, #Hg⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  rcases hgr : BtcLean.Shrincs.wotsCGrindToConstantSum pkSeed dg height.toNat index.toNat with
    err | ⟨c, ds⟩
  · wp_apply wpWotsCGrind_error marshaled H t pkSeed digest dg dd height index eG hdg err hgr
      $$ [Hr Hd] as ⟨Hr, Hd⟩
    · iframe; iexact Hg
    obtain ⟨i, rfl⟩ : ∃ i, eG = GoInterface.ok i := by
      cases eG with
      | nil => exact absurd rfl heG
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    have hspec : BtcLean.Shrincs.wotsCSign dg sk pkSeed height.toNat index.toNat
        (decide (st.Shape' = W8 1)) st.Depth'.toNat = .error err := by
      unfold BtcLean.Shrincs.wotsCSign; rw [hgr]; rfl
    rw [hspec]
    iapply HΦ
    dsimp only
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_apply wpWotsCGrind_ok marshaled H t pkSeed digest dg dd height index eG hdg c ds hgr
    $$ [Hr Hd] as ⟨Hr, Hd⟩
  · iframe; iexact Hg
  obtain ⟨hc16, hmap⟩ := BtcLean.Shrincs.wotsCMapDigest_of_grind hgr
  rw [wotsCMapDigest_eq] at hmap
  split_ifs at hmap with hsum
  have hds : wotsCDigits pkSeed dg height.toNat index.toNat c = ds := Option.some.inj hmap
  have hdslen : ds.length = 32 := by rw [← hds]; exact BtcLean.Shrincs.base2b_length ..
  have hdslt : ∀ d ∈ ds, d < 16 := by
    intro d hd; rw [← hds] at hd; exact BtcLean.Shrincs.base2b_lt _ 4 32 d hd
  wp_apply wp_slice_literal (V := w8) (ofU8 (BtcLean.Shrincs.toBytesBE 2 c))
  isplitr
  · ipureintro
    have hb := be16 (BitVec.ofNat 16 c)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    rw [hb]
    rfl
  iintro %p ⟨Hp, Hpc⟩
  wp_auto
  wp_apply wp_slice_append (V := w8) sig (ofU8 bs) _ _ (DFrac.own 1) $$ [Hs Hcap Hp]
    as %s1 ⟨Hs, Hcap, -⟩
  · iframe
  rw [← List.map_append]
  set g := fun i => BtcLean.Shrincs.wotsCChainIter
    (BtcLean.Shrincs.prf pkSeed sk (.wotsCPrf height.toNat index.toNat (decide (st.Shape' = W8 1))
      st.Depth'.toNat i)) 0 (ds.getD i 0) pkSeed height.toNat index.toNat i with hg
  set pre := bs ++ BtcLean.Shrincs.toBytesBE 2 c with hpre
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hsk
  iStructNamed Hsk
  wp_auto
  wp_apply wpWotsCSecretAddr K height index st hshape
  rw [show zero_val (GoArray w8 512) = array.mk 512 (List.replicate 512 (W8 0)) from rfl]
  have wt := array_window (V := w8) (GF := GF) x_ptr 512 0 512
    (List.replicate 512 (W8 0)) (DFrac.own 1) (by omega) le_rfl (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.nil_append,
    List.take_replicate, List.drop_replicate, Nat.zero_min, Nat.min_self, Nat.sub_self,
    List.replicate_zero, List.append_nil] at wt
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases wt $$ x with ⟨Hxs, Hxw⟩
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
  have we := array_window (V := w32) (GF := GF) idx_ptr 32 0 32
    (ds.map (fun d => BitVec.ofNat 32 d)) (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero,
    List.take_replicate, show min 32 35 = 32 from rfl] at ws we
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases ws $$ Hstart with ⟨Hfs, -⟩
  icases we $$ idx with ⟨Hts, -⟩
  rw [List.take_of_length_le (by simp [hdslen] :
    (ds.map (fun d => BitVec.ofNat 32 d)).length ≤ 32)]
  wp_apply wpWotsChains marshaled H HP t pkSeed adrs_ptr height.toNat index.toNat
    BtcLean.Shrincs.sfWotsCHash 0
    (BtcLean.Shrincs.Address.wotsCHash height.toNat index.toNat)
    (fun _ _ => rfl) sk (BtcLean.Shrincs.Address.wotsCPrf height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat)
    _ _ _ (ds.map (fun d => BitVec.ofNat 32 d)) (DFrac.own 1) 32 (fun i => ds.getD i 0)
    (by omega) (by simp [hdslen]) (wotsStops ds 32 hdslen hdslt)
    $$ [Hr adrs Hxs Hfs Hts] as ⟨Hr, Hxs, -⟩
  · iframe
    iexact Hfs
  wp_apply wp_slice_append (V := w8) _ _ _
    (ofU8 (BtcLean.Shrincs.concat ((List.range 32).map g))) (DFrac.own 1)
    $$ [Hs Hcap Hxs] as %s' ⟨Hs, Hcap, -⟩
  · iframe
  rw [← List.map_append]
  have hspec : BtcLean.Shrincs.wotsCSign dg sk pkSeed height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat =
      .ok (BtcLean.Shrincs.toBytesBE 2 c ++ BtcLean.Shrincs.concat ((List.range 32).map g)) := by
    unfold BtcLean.Shrincs.wotsCSign; rw [hgr]; rfl
  rw [hspec]
  iapply HΦ
  dsimp only
  rw [hpre, List.append_assoc]
  iframe
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · ipureintro; rfl

end
end ShrincsGo
end Perennial
