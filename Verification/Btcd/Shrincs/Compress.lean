import Shrincs.HGrind
import Shrincs.Lanes

/-!
  # `lanes.setPrefix`, `lanes.set` and `(*hasher).compress`

  `lanes.go` keeps four 64-byte SHA-256 blocks that share their first 16
  bytes: one 16-byte `head` and four 48-byte `tail`s. `setPrefix` writes the
  head from an address, `set` writes one lane's tail (the low half of the
  chain word, the step word, one or two 16-byte nodes and the SHA-256 padding)
  and `(*hasher).compress(count)` compresses the first `count` lanes from the
  `pk_seed` chaining words into the 16-byte `out` nodes.

  The snapshot is built with `purego`, so `haveCompress4` is `false` and
  `compress` takes its portable path: per lane it copies the head and the tail
  into `buf`, restores the `pk_seed` midstate with `UnmarshalBinary`, writes
  the 64-byte block and reads the chaining words back with `AppendBinary`.
  The proof reuses `finish`'s hypotheses, `UnmarshalContract` and
  `AppendContract`. The assembly `compress4` path is `Lanes.lean`'s
  `Compress4Contract` and is not covered here.

  `compressLane pre head tail` is the node one lane produces, the first 16
  digest bytes of the chaining words after compressing `pre ++ head ++ tail`,
  and `compressOuts` is the `out` array after `compress(count)`. With
  `pre = pk_seed ‖ 0^48` the node is `Lanes.lean`'s `laneOut` from the
  `pk_seed` chaining words, and with the head and tail that `setPrefix` and
  `set` write it is the spec's `hashF`.

  Checked claims:
  - `wpSetPrefix`: `setPrefix(adrs)` sets the head to the address's first 16
    bytes.
  - `wpLanesSetNil`: `set(i, c, j, left, nil)` sets tail `i` to
    `ShrincsLanes.laneTail c j x`.
  - `wpLanesSet`: `set(i, c, j, left, right)` sets tail `i` to the two words,
    both nodes and the padding of a 54-byte message.
  - `wpPutUint32Tail`: `PutUint32(a[lo:], v)` overwrites four bytes of an
    array.
  - `wpCompress`: `compress(count)` sets `out` to `compressOuts`, assuming
    `UnmarshalContract` and `AppendContract`.
  - `compressOuts_succ`, `compressOuts_getElem`: the outputs one lane at a
    time.
  - `compressLane_seedState`: with `pre = pk_seed ‖ 0^48`, a lane's node is
    `ShrincsLanes.laneOut (ShrincsLanes.seedState pkSeed) head tail`.
  - `compressLane_hashF`: with the head and tail `setPrefix` and `set` write,
    a lane's node is `hashF pkSeed adr x`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The node `compress` leaves for one lane: the first 16 bytes of the chaining
words after compressing `pre`, then the 64-byte block `head ++ tail`, from the
SHA-256 initial state. -/
noncomputable def compressLane (pre head tail : List w8) : node :=
  array.mk 16 ((TxscriptHash.S256.digestBytes (TxscriptHash.S256.compressAll
    TxscriptHash.S256.init (pre ++ head ++ tail))).take 16)

/-- The output nodes after `compress(count)` on lanes `l`: the `compressLane`
nodes of the first `count` tails, then the old outputs. -/
noncomputable def compressOuts (pre : List w8) (l : lanes) (count : Nat) : List node :=
  (l.tail'.arr.take count).map (fun tl => compressLane pre l.head'.arr tl.arr) ++
    l.out'.arr.drop count

/-- Lanes `l` after `compress(count)`: the outputs are `compressOuts pre l
count` and the head and tails are unchanged. -/
noncomputable def compressLanes (pre : List w8) (l : lanes) (count : Nat) : lanes :=
  { l with out' := array.mk 4 (compressOuts pre l count) }

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- Setting entry `j` of `compressOuts pre l j` to the node of lane `j` gives
`compressOuts pre l (j + 1)`. -/
theorem compressOuts_succ (pre : List w8) (l : lanes) (j : Nat) (hj : j < l.tail'.arr.length)
    (hjo : j < l.out'.arr.length) :
    (compressOuts pre l j).set j (compressLane pre l.head'.arr (l.tail'.arr[j]).arr) =
      compressOuts pre l (j + 1) := by
  unfold compressOuts
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.drop_eq_getElem_cons hjo, List.set_append_right _ _ (by simp)]
  simp only [List.length_map, List.length_take, List.append_assoc, List.map_cons, List.map_nil,
    List.singleton_append, show j - min j l.tail'.arr.length = 0 by omega, List.set_cons_zero]

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- For `k < count ≤ 4` lanes, entry `k` of `compressOuts pre l count` is the
node `compressLane pre` gives for the head and tail `k`. -/
theorem compressOuts_getElem (pre : List w8) (l : lanes) (count k : Nat) (hk : k < count)
    (hc : count ≤ l.tail'.arr.length) (h : k < (compressOuts pre l count).length) :
    (compressOuts pre l count)[k] =
      compressLane pre l.head'.arr (l.tail'.arr[k]'(by omega)).arr := by
  simp only [compressOuts]
  rw [List.getElem_append_left (by simp; omega)]
  simp

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- With `pre = pk_seed ++ 0^48` for a 16-byte `pk_seed`, a 16-byte head and a
48-byte tail, the node `compressLane pre head tail` holds the bytes of
`ShrincsLanes.laneOut` from the `pk_seed` chaining words `seedState pkSeed`. -/
theorem compressLane_seedState (pkSeed : List UInt8) (head tail : List w8)
    (hpk : pkSeed.length = 16) (hh : head.length = 16) (ht : tail.length = 48) :
    (compressLane (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) head tail).arr =
      ShrincsLanes.laneOut (ShrincsLanes.seedState pkSeed) head tail := by
  have hpre := seedBlock_length pkSeed hpk
  have hcb := TxscriptHash.S256.compressAll_cons_block (ShrincsLanes.seedState pkSeed)
    (head ++ tail) [] (by simp [hh, ht])
  rw [List.append_nil, TxscriptHash.S256.compressAll_short _ [] (by simp)] at hcb
  simp only [compressLane, ShrincsLanes.laneOut]
  rw [List.append_assoc, TxscriptHash.S256.compressAll_append _ _ _ (by rw [hpre]), ← hcb]
  rfl

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- With `pre = pk_seed ++ 0^48` for a 16-byte `pk_seed`, the head set to the
first 16 bytes of `pack h i ty w1 0 0`, and the tail `laneTail c j x` for a
chain index `c < 2^16` and a 16-byte node `x`, the node `compressLane` returns
holds `hashF pkSeed adr x` for any address `adr` that serializes as
`pack h i ty w1 c j`. -/
theorem compressLane_hashF (pkSeed : List UInt8) (hpk : pkSeed.length = 16)
    (h i ty w1 c j : Nat) (x : List UInt8) (hc : c < 2 ^ 16) (hx : x.length = 16)
    (adr : BtcLean.Shrincs.Address)
    (hadr : adr.toBytes = BtcLean.Shrincs.Address.pack h i ty w1 c j) :
    (compressLane (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48))
        (ofU8 ((BtcLean.Shrincs.Address.pack h i ty w1 0 0).take 16))
        (ShrincsLanes.laneTail c j x)).arr =
      ofU8 (BtcLean.Shrincs.hashF pkSeed adr x) := by
  rw [compressLane_seedState _ _ _ hpk
    (by simp [ofU8, BtcLean.Shrincs.Address.pack_length])
    (ShrincsLanes.laneTail_length c j x hx)]
  have hl := ShrincsLanes.laneOut_seedState pkSeed adr x hpk hx
  simp only [ShrincsLanes.laneOut, List.nil_append] at hl ⊢
  rw [ShrincsLanes.laneTail_pack _ _ _ _ _ _ _ hc, ← hadr, hl]

/-- `PutUint32(a[lo:], v)` of a `bigEndian` value on an `n`-byte array, with
`lo + 4 ≤ n`, overwrites bytes `lo` to `lo + 3` with the big-endian bytes of
`v`. -/
theorem wpPutUint32Tail [encoding.binary.bigEndian.TypeAssumptions]
    (be : encoding.binary.bigEndian) (l : Loc) (n lo : Nat) (B : List w8)
    (v : w32) (hB : B.length = n) (hhi : lo + 4 ≤ n) (hn : n < 2 ^ 63) :
    {{ (l ↦ (array.mk (n : Int) B : GoArray w8 n) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.bigEndian.ty go!"PutUint32" #be))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (lo : Int))) l)
          (W64 (n : Int) - W64 (lo : Int)) (W64 (n : Int) - W64 (lo : Int))))) (Val #v))
    {{ RET #(); l ↦ (array.mk (n : Int)
        (B.take lo ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 v.toNat) ++ B.drop (lo + 4)) :
          GoArray w8 n) }} := by
  iintro %Φ Hl HΦ
  have wl := array_window (V := w8) (GF := GF) l n lo n B (DFrac.own 1) (by omega) le_rfl hn
  have hlo' : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    have : (lo : Int) < 2 ^ 63 := by omega
    word
  rw [hlo']
  icases wl $$ Hl with ⟨Hls, Hlw⟩
  have hsplit : (B.drop lo).take (n - lo) = (B.drop lo).take 4 ++ B.drop (lo + 4) := by
    rw [List.take_of_length_le (by simp; omega)]
    conv_lhs => rw [← List.take_append_drop 4 (B.drop lo)]
    rw [List.drop_drop, Nat.add_comm]
  rw [hsplit]
  wp_apply wpPutUint32 be _ ((B.drop lo).take 4) (B.drop (lo + 4)) v (by simp; omega)
    $$ [Hls] as Hls
  · iframe
  have hl4 : (ofU8 (BtcLean.Shrincs.toBytesBE 4 v.toNat)).length = 4 :=
    ofU8_toBytesBE_length 4 v.toNat
  ihave Hl := Hlw $$ %_ %(by simp only [List.length_append, hl4, List.length_drop]; omega) Hls
  have h4 : List.take lo B ++ (ofU8 (BtcLean.Shrincs.toBytesBE 4 v.toNat) ++
      List.drop (lo + 4) B) ++ List.drop n B =
      List.take lo B ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 v.toNat) ++ List.drop (lo + 4) B := by
    rw [show List.drop n B = [] from List.drop_of_length_le (by omega)]; simp
  rw [h4]
  iapply HΦ
  iframe

/-- `setPrefix(adrs)` copies the first 16 bytes of the address into the lanes'
shared head and changes nothing else. -/
theorem wpSetPrefix (K : ShrincsCode) (l : Loc) (lv : lanes) (adrs : Loc) (a : List w8)
    (da : DFrac) (ha : a.length = 22) :
    {{ (l ↦ lv ∗ adrs ↦{da} (array.mk 22 a : GoArray w8 22) : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType lanes.ty @!! go!"setPrefix")) (Val #adrs))
    {{ RET #(); l ↦ { lv with head' := array.mk 16 (a.take 16) } ∗
        adrs ↦{da} (array.mk 22 a : GoArray w8 22) }} := by
  have := K.lanes_type; have := K.node_type; have := K.address_type
  obtain ⟨⟨hl⟩, tl, ou⟩ := lv
  iintro %Φ ⟨Hl, Ha⟩ HΦ
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨head, tail, out, -⟩
  iNamed
  wp_auto
  ihave %Hhl := array_len _ _ _ _ $$ head
  have hhl : hl.length = 16 := by omega
  have c := wpCopyPrefixInto (GF := GF) (l.[lanes, go!"head"]) 16 0 hl adrs 22 16 a da
    hhl ha (by omega) (by omega) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c
  wp_apply c $$ [head Ha] as %r ⟨head, Ha⟩
  · iframe
  rw [show List.take 0 hl ++ List.take 16 a ++ List.drop (0 + 16) hl = List.take 16 a by
    rw [List.drop_of_length_le (by omega)]; simp]
  iapply HΦ
  iframe
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- `set(i, word2, word3, left, nil)` for lane `i < 4` and a 16-byte node `x`
at `left` sets tail `i` to `ShrincsLanes.laneTail word2 word3 x` and changes no
other tail, the head or the outputs; the node is given back. -/
theorem wpLanesSetNil (K : ShrincsCode) (l : Loc) (lv : lanes) (i : Nat) (hi : i < 4)
    (word2 : w16) (word3 : w32) (left : Loc) (x : List UInt8) (dl : DFrac)
    (hx : x.length = 16) :
    {{ (l ↦ lv ∗ left ↦{dl} (array.mk 16 (ofU8 x) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (Val (l @!! go.GoType.PointerType lanes.ty @!! go!"set"))
        (Val #(W64 (i : Int)))) (Val #word2)) (Val #word3)) (Val #left)) (Val #(null : Loc)))
    {{ RET #(); l ↦ { lv with tail' := array.mk 4 (lv.tail'.arr.set i
          (array.mk 48 (ShrincsLanes.laneTail word2.toNat word3.toNat x))) } ∗
        left ↦{dl} (array.mk 16 (ofU8 x) : GoArray w8 16) }} := by
  have := K.lanes_type; have := K.node_type; have := K.bigEndian_type
  obtain ⟨hd, ⟨tl⟩, ou⟩ := lv
  iintro %Φ ⟨Hl, Hleft⟩ HΦ
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨head, tail, out, -⟩
  iNamed
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  wp_auto
  have hiz : sint.Z (W64 (i : Int)) = (i : Int) := by
    have : (i : Int) < 2 ^ 63 := by omega
    word
  rw [hiz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
  ihave %Htl := array_len _ _ _ _ $$ tail
  have htl : tl.length = 4 := by omega
  icases array_acc (V := GoArray w8 48) (l.[lanes, go!"tail"]) (i : Int) _ 4 (array.mk 4 tl)
    (tl[i]'(by omega)) (by omega) (by simp [List.getElem?_eq_getElem (show i < tl.length by omega)])
    $$ tail with ⟨Te, Tw⟩
  wp_auto
  set E := arrayIndexRef (GoArray w8 48) (i : Int) (l.[lanes, go!"tail"]) with hE
  rw [show (zero_val (GoArray w8 48)) = array.mk ((48 : Nat) : Int) (List.replicate 48 (W8 0))
    from rfl]
  wp_method_call
  wp_auto
  have c1 := wpPutUint16Tail (GF := GF) (zero_val _) E 48 0 (List.replicate 48 (W8 0)) word2
    (by simp) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c1
  wp_apply c1 $$ [Te] as Te
  · iexact Te
  wp_method_call
  wp_auto
  set B1 := List.take 0 (List.replicate 48 (W8 0)) ++
    ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat) ++ List.drop (0 + 2) (List.replicate 48 (W8 0))
    with hB1
  have hB1l : B1.length = 48 := by simp [hB1]
  have c2 := wpPutUint32Tail (GF := GF) (zero_val _) E 48 2 B1 word3 hB1l (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat] at c2
  wp_apply c2 $$ [Te] as Te
  · iexact Te
  set B2 := List.take 2 B1 ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 word3.toNat) ++
    List.drop (2 + 4) B1 with hB2
  have hB2l : B2.length = 48 := by simp [hB2, hB1l]
  have hX : (ofU8 x).length = 16 := by simp [ofU8, hx]
  have c3 := wpCopyArrayInto (GF := GF) E 48 6 B2 left 16 (ofU8 x) dl hB2l hX (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat] at c3
  wp_apply c3 $$ [Te Hleft] as %r3 ⟨Te, Hleft⟩
  · iframe
  set B3 := List.take 6 B2 ++ ofU8 x ++ List.drop (6 + 16) B2 with hB3
  have hB3l : B3.length = 48 := by simp [hB3, hB2l, hX]
  rw [show sint.Z (W64 22) = ((22 : Nat) : Int) from rfl]
  wp_apply crypto.sha1.wp_store_array_elem (t := go.byte) E 48 B3 22 (by omega) (W8 128)
    $$ [Te] as Te
  · iexact Te
  wp_method_call
  wp_auto
  have c4 := wpPutUint64At (GF := GF) (zero_val _) E 48 40 (B3.set 22 (W8 128))
    ((W64 80 + W64 22) * W64 8) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at c4
  rw [show sint.Z (W64 40) = (40 : Int) from rfl]
  wp_apply c4 $$ [Te] as Te
  · iexact Te
  have hbe2 := ofU8_toBytesBE_length 2 word2.toNat
  have hbe4 := ofU8_toBytesBE_length 4 word3.toNat
  have e1 : B1 = ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat) ++ List.replicate 46 (W8 0) := by
    simp [hB1]
  have e2 : B2 = ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat) ++
      ofU8 (BtcLean.Shrincs.toBytesBE 4 word3.toNat) ++ List.replicate 42 (W8 0) := by
    rw [hB2, e1]
    simp [hbe2, List.drop_append]
  have e3 : B3 = ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x) ++ List.replicate 26 (W8 0) := by
    rw [hB3, e2]
    simp [hbe2, hbe4, List.drop_append, List.take_append, ofU8, List.take_of_length_le,
      List.drop_of_length_le]
  have hM : (ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x)).length = 22 := by
    simp [ofU8, BtcLean.Shrincs.toBytesBE_length, hx]
  have hfin : List.take 40 (B3.set 22 (W8 128)) ++
      ofU8 (BtcLean.Shrincs.toBytesBE 8 ((W64 80 + W64 22) * W64 8 : w64).toNat) ++
      List.drop 48 (B3.set 22 (W8 128)) =
      ShrincsLanes.laneTail word2.toNat word3.toNat x := by
    rw [e3]
    simp only [ShrincsLanes.laneTail]
    generalize ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x) = M at hM ⊢
    rw [List.set_append_right _ _ (by omega), hM]
    simp [padTail, paddedLen, List.take_append, hM, List.drop_append,
      List.take_of_length_le (show M.length ≤ 40 by omega)]
  rw [hfin]
  ihave Ht := Tw $$ %_ Te
  simp only [Int.toNat_natCast]
  iapply HΦ
  iframe
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe


/-- `set(i, word2, word3, left, right)` for lane `i < 4` and 16-byte nodes `x`
at `left` and `y` at `right` sets tail `i` to the big-endian `word2` and
`word3`, then `x`, then `y`, then the padding of a 54-byte message, and changes
no other tail, the head or the outputs; both nodes are given back. -/
theorem wpLanesSet (K : ShrincsCode) (l : Loc) (lv : lanes) (i : Nat) (hi : i < 4)
    (word2 : w16) (word3 : w32) (left : Loc) (x : List UInt8) (dl : DFrac)
    (right : Loc) (y : List UInt8) (dr : DFrac) (hx : x.length = 16) (hy : y.length = 16) :
    {{ (l ↦ lv ∗ left ↦{dl} (array.mk 16 (ofU8 x) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 y) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (Val (l @!! go.GoType.PointerType lanes.ty @!! go!"set"))
        (Val #(W64 (i : Int)))) (Val #word2)) (Val #word3)) (Val #left)) (Val #right))
    {{ RET #(); l ↦ { lv with tail' := array.mk 4 (lv.tail'.arr.set i
          (array.mk 48 (ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
            BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x ++ y) ++ padTail 54))) } ∗
        left ↦{dl} (array.mk 16 (ofU8 x) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 y) : GoArray w8 16) }} := by
  have := K.lanes_type; have := K.node_type; have := K.bigEndian_type
  obtain ⟨hd, ⟨tl⟩, ou⟩ := lv
  iintro %Φ ⟨Hl, Hleft, Hright⟩ HΦ
  ihave %Hrn := typedPointsto_not_null _ _ _ $$ Hright
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨head, tail, out, -⟩
  iNamed
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  wp_auto
  have hiz : sint.Z (W64 (i : Int)) = (i : Int) := by
    have : (i : Int) < 2 ^ 63 := by omega
    word
  rw [hiz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
  ihave %Htl := array_len _ _ _ _ $$ tail
  have htl : tl.length = 4 := by omega
  icases array_acc (V := GoArray w8 48) (l.[lanes, go!"tail"]) (i : Int) _ 4 (array.mk 4 tl)
    (tl[i]'(by omega)) (by omega) (by simp [List.getElem?_eq_getElem (show i < tl.length by omega)])
    $$ tail with ⟨Te, Tw⟩
  wp_auto
  set E := arrayIndexRef (GoArray w8 48) (i : Int) (l.[lanes, go!"tail"]) with hE
  rw [show (zero_val (GoArray w8 48)) = array.mk ((48 : Nat) : Int) (List.replicate 48 (W8 0))
    from rfl]
  wp_method_call
  wp_auto
  have c1 := wpPutUint16Tail (GF := GF) (zero_val _) E 48 0 (List.replicate 48 (W8 0)) word2
    (by simp) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c1
  wp_apply c1 $$ [Te] as Te
  · iexact Te
  wp_method_call
  wp_auto
  set B1 := List.take 0 (List.replicate 48 (W8 0)) ++
    ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat) ++ List.drop (0 + 2) (List.replicate 48 (W8 0))
    with hB1
  have hB1l : B1.length = 48 := by simp [hB1]
  have c2 := wpPutUint32Tail (GF := GF) (zero_val _) E 48 2 B1 word3 hB1l (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat] at c2
  wp_apply c2 $$ [Te] as Te
  · iexact Te
  set B2 := List.take 2 B1 ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 word3.toNat) ++
    List.drop (2 + 4) B1 with hB2
  have hB2l : B2.length = 48 := by simp [hB2, hB1l]
  have hX : (ofU8 x).length = 16 := by simp [ofU8, hx]
  have c3 := wpCopyArrayInto (GF := GF) E 48 6 B2 left 16 (ofU8 x) dl hB2l hX (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat] at c3
  wp_apply c3 $$ [Te Hleft] as %r3 ⟨Te, Hleft⟩
  · iframe
  set B3 := List.take 6 B2 ++ ofU8 x ++ List.drop (6 + 16) B2 with hB3
  have hB3l : B3.length = 48 := by simp [hB3, hB2l, hX]
  simp only [Hrn, decide_false, Bool.not_false]
  wp_auto
  have hY : (ofU8 y).length = 16 := by simp [ofU8, hy]
  have c5 := wpCopyArrayInto (GF := GF) E 48 22 B3 right 16 (ofU8 y) dr hB3l hY (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat] at c5
  wp_apply c5 $$ [Te Hright] as %r5 ⟨Te, Hright⟩
  · iframe
  set B4 := List.take 22 B3 ++ ofU8 y ++ List.drop (22 + 16) B3 with hB4
  have hB4l : B4.length = 48 := by simp [hB4, hB3l, hY]
  rw [show (W64 22 + W64 16 : w64) = W64 38 from rfl,
    show sint.Z (W64 38) = ((38 : Nat) : Int) from rfl]
  wp_apply crypto.sha1.wp_store_array_elem (t := go.byte) E 48 B4 38 (by omega) (W8 128)
    $$ [Te] as Te
  · iexact Te
  wp_method_call
  wp_auto
  have c4 := wpPutUint64At (GF := GF) (zero_val _) E 48 40 (B4.set 38 (W8 128))
    ((W64 80 + W64 38) * W64 8) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at c4
  rw [show sint.Z (W64 40) = (40 : Int) from rfl]
  wp_apply c4 $$ [Te] as Te
  · iexact Te
  have hbe2 := ofU8_toBytesBE_length 2 word2.toNat
  have hbe4 := ofU8_toBytesBE_length 4 word3.toNat
  have e1 : B1 = ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat) ++ List.replicate 46 (W8 0) := by
    simp [hB1]
  have e2 : B2 = ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat) ++
      ofU8 (BtcLean.Shrincs.toBytesBE 4 word3.toNat) ++ List.replicate 42 (W8 0) := by
    rw [hB2, e1]
    simp [hbe2, List.drop_append]
  have e3 : B3 = ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x) ++ List.replicate 26 (W8 0) := by
    rw [hB3, e2]
    simp [hbe2, hbe4, List.drop_append, List.take_append, ofU8, List.take_of_length_le,
      List.drop_of_length_le]
  have hM : (ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x)).length = 22 := by
    simp [ofU8, BtcLean.Shrincs.toBytesBE_length, hx]
  have e4 : B4 = ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x ++ y) ++ List.replicate 10 (W8 0) := by
    rw [hB4, e3, show ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
        BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x ++ y) =
        ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
          BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x) ++ ofU8 y by simp [ofU8]]
    generalize ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x) = M at hM ⊢
    simp [List.drop_append, hM]
  have hM' : (ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x ++ y)).length = 38 := by
    simp [ofU8, BtcLean.Shrincs.toBytesBE_length, hx, hy]
  have hfin : List.take 40 (B4.set 38 (W8 128)) ++
      ofU8 (BtcLean.Shrincs.toBytesBE 8 ((W64 80 + W64 38) * W64 8 : w64).toNat) ++
      List.drop 48 (B4.set 38 (W8 128)) =
      ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++ BtcLean.Shrincs.toBytesBE 4 word3.toNat ++
        x ++ y) ++ padTail 54 := by
    rw [e4]
    generalize ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x ++ y) = M at hM' ⊢
    rw [List.set_append_right _ _ (by omega), hM']
    simp [padTail, paddedLen, List.take_append, hM', List.drop_append,
      List.take_of_length_le (show M.length ≤ 40 by omega)]
  rw [hfin]
  ihave Ht := Tw $$ %_ Te
  simp only [Int.toNat_natCast]
  iapply HΦ
  iframe
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe


set_option linter.unusedTactic false in
-- `irename` clears the inaccessible `"_" ∷ True` hypotheses `iStructNamed`
-- leaves; the linter reports it as doing nothing.
/-- **`compress(count)` compresses the first `count` lanes.** With `t.w`,
`t.restore` and `t.save` the same SHA-256 digest, the midstate holding the
marshaled state of a digest that has absorbed the 64-byte `pre`, the unmarshal
and append contracts, and `count ≤ 4`, `t.compress(count)` sets the lanes'
outputs to `compressOuts pre lanes count`: output `k < count` is the first 16
digest bytes of the chaining words after compressing `pre ++ head ++ tail k`,
and the rest are unchanged. Afterwards only the hasher's buffer and state
have changed besides the outputs, and the digest has absorbed some message. -/
theorem wpCompress (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (HA : AppendContract (GF := GF))
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs pre : List w8) (count : Nat)
    (hf : DigestFields v ii) (hms : marshaled pre v.midstate'.arr) (hpre : pre.length = 64)
    (hcount : count ≤ 4) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"compress"))
        (Val #(W64 (count : Int))))
    {{ RET #(); (∃ (bf : GoArray w8 640) (st : GoArray w8 108),
          t ↦ { v with buf' := bf, state' := st, lanes' := compressLanes pre v.lanes' count }) ∗
        ∃ bs', sha256Digest ii bs' }} := by
  have := K.hasher_type; have := KS.digest_type; have := KS.hash_type
  have := K.binaryUnmarshaler_type; have := K.node_type; have := K.binaryAppender_type
  have := K.lanes_type
  obtain ⟨vw, vr, vs, ⟨ml⟩, ⟨bufl⟩, vst, vch, ⟨⟨hd⟩, ⟨tl⟩, ⟨ol⟩⟩⟩ := v
  obtain ⟨hw, hr, hs⟩ := hf
  simp only at hw hr hs hms ⊢
  subst hw hr hs
  iintro %Φ ⟨#Hpkg, Ht, Hdig⟩ HΦ
  wp_method_call
  wp_call
  icases Hdig with ⟨%p, %d, %Hii, Hp, %Hd⟩
  subst Hii
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  ihave %Hln := typedPointsto_not_null _ _ _ $$ lanes
  iStructNamed lanes
  irename : ("_" ∷ True) => Htrue
  iclear Htrue
  irename : ("_" ∷ True) => Htrue
  iclear Htrue
  wp_auto
  ihave %Hbl := array_len _ _ _ _ $$ buf
  ihave %Hhl := array_len _ _ _ _ $$ head
  have hbl : bufl.length = 640 := by omega
  have hhl : hd.length = 16 := by omega
  have c0 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 640 0 bufl
    (t.[hasher, go!"lanes"].[lanes, go!"head"]) 16 hd (DFrac.own 1) hbl hhl (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c0
  wp_apply c0 $$ [buf head] as %r0 ⟨buf, head⟩
  · iframe
  set L := t.[hasher, go!"lanes"] with hL
  set lv : lanes := { head' := array.mk 16 hd, tail' := array.mk 4 tl, out' := array.mk 4 ol }
    with hlv
  ihave %Htl := array_len _ _ _ _ $$ tail
  ihave %Hol := array_len _ _ _ _ $$ out
  have htl : tl.length = 4 := by omega
  have hol : ol.length = 4 := by omega
  ihave IH : iprop(∃ (j k : w64) (bf : List w8) (st : GoArray w8 108) (d' : Digest)
      (m : List w8),
      "ri" ∷ «$range_i_ptr» ↦ j ∗ "i" ∷ i_ptr ↦ k ∗
      "buf" ∷ t.[hasher, go!"buf"] ↦ (array.mk 640 bf : GoArray w8 640) ∗
      "state" ∷ t.[hasher, go!"state"] ↦ st ∗
      "out" ∷ L.[lanes, go!"out"] ↦
        (array.mk 4 (compressOuts pre lv (sint.Z j).toNat) : GoArray node 4) ∗
      "Hp" ∷ p ↦ d' ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ count ∧ bf.take 16 = hd ∧
        bf.length = 640 ∧ absorbed d' m⌝) $$ [«$range_i» i buf state out Hp]
  · iexists W64 0, _, _, _, d, bs
    iframe
    ipureintro
    refine ⟨by decide, by simp, ?_, by simp; omega, Hd⟩
    simp [hhl]
  ihave #Hw := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #p) $$ Hpkg
  wp_for IH
  by_cases hlt : sint.Z j < sint.Z (W64 (count : Int))
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    obtain ⟨Hj0, Hjc, Hbf16, Hbfl, Habs⟩ := Hinv
    have hcz : sint.Z (W64 (count : Int)) = (count : Int) := by
      have : (count : Int) < 2 ^ 63 := by omega
      word
    rw [hcz] at hlt
    set jn := (sint.Z j).toNat with hjn
    have hjz : sint.Z j = (jn : Int) := by omega
    have hjn4 : jn < 4 := by omega
    rw [hjz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
    icases array_acc (V := GoArray w8 48) (L.[lanes, go!"tail"]) (jn : Int) _ 4 (array.mk 4 tl)
      (tl[jn]'(by omega)) (by omega)
      (by simp [List.getElem?_eq_getElem (show jn < tl.length by omega)]) $$ tail with ⟨Te, Tw⟩
    set ET := arrayIndexRef (GoArray w8 48) (jn : Int) (L.[lanes, go!"tail"]) with hET
    ihave %HTl := array_len _ _ _ _ $$ Te
    have hTl : (tl[jn]'(by omega)).arr.length = 48 := by omega
    wp_auto
    have c1 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 640 16 bf ET 48
      (tl[jn]'(by omega)).arr (DFrac.own 1) Hbfl hTl (by omega) (by norm_num)
    simp only [Nat.cast_ofNat] at c1
    wp_apply c1 $$ [buf Te] as %r1 ⟨buf, Te⟩
    · iframe
    ihave tail := Tw $$ %_ Te
    rw [show (array.mk 4 tl : GoArray (GoArray w8 48) 4).arr.set (jn : Int).toNat
      (array.mk 48 (tl[jn]'(by omega)).arr) = tl by
        simp only [Int.toNat_natCast]; exact List.set_getElem_self _]
    ihave %Hml := array_len _ _ _ _ $$ midstate
    have hml : ml.length = 108 := by omega
    have wm := array_window (V := w8) (GF := GF) (t.[hasher, go!"midstate"]) 108 0 108 ml
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, List.drop_zero, Nat.sub_zero, List.take_zero,
      List.nil_append, List.take_of_length_le (le_of_eq hml),
      List.drop_of_length_le (le_of_eq hml), List.append_nil] at wm
    rw [show sint.Z (W64 0) = (0 : Int) from rfl]
    icases wm $$ midstate with ⟨Hms, Hmw⟩
    wp_apply HU p d' pre ml _ (DFrac.own 1) Habs.2.2 hms $$ [Hp Hms] as ⟨%d1, Hp, %Hd1, Hms⟩
    · iframe
    ihave midstate := Hmw $$ %ml %hml Hms
    set B := List.take 16 bf ++ (tl[jn]'(by omega)).arr ++ List.drop (16 + 48) bf with hB
    have hBl : B.length = 640 := by simp [hB, hTl]; omega
    have wb := array_window (V := w8) (GF := GF) (t.[hasher, go!"buf"]) 640 0 64 B
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, List.drop_zero, Nat.sub_zero] at wb
    icases wb $$ buf with ⟨Hbs, Hbw⟩
    rw [show sint.Z (W64 0) = (0 : Int) from rfl]
    wp_apply (TxscriptSighash.writeSpec_write (interface.mk (go.GoType.PointerType Digest.ty) #p)
        (sha256Digest (GF := GF) (interface.mk (go.GoType.PointerType Digest.ty) #p)) pre _ _ _)
        $$ [Hp Hbs] as ⟨Hdig, Hbs⟩
    · iframe Hw Hbs
      iexists p, d1
      iframe
      ipureintro; exact ⟨rfl, Hd1⟩
    ihave buf := Hbw $$ %_ %(by simp; omega) Hbs
    icases Hdig with ⟨%p', %d2, %Hii, Hp, %Hd2⟩
    simp only [GoInterfaceOk.mk.injEq, _root_.true_and] at Hii
    have hpq : p = p' := go.intoVal_inj Hii
    subst hpq
    have hBB : List.take 0 B ++ List.take 64 B ++ List.drop 64 B = B := by
      simp
    rw [hBB]
    ihave Hst := array_emptySlice (GF := GF) (t.[hasher, go!"state"]) 108 (by norm_num) st
      $$ state
    icases Hst with ⟨Hsl, Hcap⟩
    have hm64 : (pre ++ List.take 64 B).length % 64 = 0 := by
      simp [hpre, hBl]
    rw [show sint.Z (W64 0) = (0 : Int) from rfl]
    wp_apply HA p d2 _ _ [] Hd2 hm64 $$ [Hp Hsl Hcap] as %sv ⟨%ms, Hp, Hs, Hc, %Hms, Hu⟩
    · iframe
    ihave %Hsl := ownSlice_len _ _ _ $$ Hs
    ihave %Hsw := ownSliceCap_wf _ _ $$ Hc
    simp only [List.nil_append] at Hsl ⊢
    have hCOl : (compressOuts pre lv jn).length = 4 := by
      simp [compressOuts, hlv, htl, hol]; omega
    rw [hjz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
    icases array_acc (V := node) (L.[lanes, go!"out"]) (jn : Int) _ 4
      (array.mk 4 (compressOuts pre lv jn))
      ((compressOuts pre lv jn)[jn]'(by omega)) (by omega)
      (by simp [List.getElem?_eq_getElem (show jn < (compressOuts pre lv jn).length by omega)])
      $$ out with ⟨Oe, Ow⟩
    set EO := arrayIndexRef node (jn : Int) (L.[lanes, go!"out"]) with hEO
    wp_auto
    set O := (compressOuts pre lv jn)[jn]'(by omega) with hO
    ihave %HOl := array_len _ _ _ _ $$ Oe
    have hOl : O.arr.length = 16 := by exact_mod_cast HOl.symm
    have hdl : (TxscriptHash.S256.digestBytes (TxscriptHash.S256.compressAll
        TxscriptHash.S256.init (pre ++ List.take 64 B))).length = 32 := by
      simp [TxscriptHash.S256.digestBytes, crypto.sha1.bytes32]
    have hml36 : 36 ≤ ms.length := by
      have := congrArg List.length Hms
      rw [hdl, List.length_take, List.length_drop] at this
      omega
    have hlen : sint.Z sv.len = (ms.length : Int) := by
      have : sint.nat sv.len = ms.length := Hsl.1.symm
      rw [← this]; have := Hsl.2; word
    rw [show sint.Z (W64 4) = (4 : Int) from rfl, ite_eq_left_of_eq_true _ _
      (eq_true ⟨by norm_num, by rw [hlen]; omega, Hsw.2⟩)]
    have hsp := ownSlice_split_all (V := w8) (GF := GF) (W64 4) sv (DFrac.own 1) ms
      ⟨by decide, by rw [hlen, show sint.Z (W64 4) = (4 : Int) from rfl]; omega⟩
    icases hsp.1 $$ Hs with ⟨Hs1, Hs2⟩
    have wo := array_window (V := w8) (GF := GF) EO 16 0 16 O.arr
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wo
    rw [show sint.Z (W64 0) = (0 : Int) from rfl]
    icases wo $$ Oe with ⟨Hos, How⟩
    wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hos Hs2] as %n ⟨%Hn, Hos, Hs2⟩
    · iframe
    have h4 : sint.nat (W64 4) = 4 := rfl
    have hos : List.take (List.take 16 O.arr).length (List.drop 4 ms) ++
        List.drop (List.drop 4 ms).length (List.take 16 O.arr) =
        List.take 16 (List.drop 4 ms) := by
      rw [List.drop_of_length_le (by simp [hOl]; omega :
        (List.take 16 O.arr).length ≤ (List.drop 4 ms).length), List.append_nil,
        List.length_take, hOl, Nat.min_self]
    rw [h4, hos]
    ihave Oe := How $$ %_ %(by simp; omega) Hos
    ihave Hs := hsp.2 $$ [Hs1 Hs2]
    · iframe
    ihave Hst := Hu $$ [Hs Hc]
    · iframe
    ihave Hst := emptySlice_array (GF := GF) (t.[hasher, go!"state"]) 108 (by norm_num) $$ Hst
    icases Hst with ⟨%st', Hst⟩
    ihave out := Ow $$ %_ Oe
    have hnode : (array.mk 16 (List.take 0 O.arr ++ List.take 16 (List.drop 4 ms) ++
        List.drop 16 O.arr) : node) = compressLane pre hd (tl[jn]'(by omega)).arr := by
      have h1 : List.take 16 (List.drop 4 ms) = List.take 16 (List.take 32 (List.drop 4 ms)) := by
        rw [List.take_take]; rfl
      have hB64 : List.take 64 B = hd ++ (tl[jn]'(by omega)).arr := by
        rw [hB, List.take_left' (by simp [hTl]; omega), Hbf16]
      simp only [List.take_zero, List.nil_append, List.drop_of_length_le (le_of_eq hOl),
        List.append_nil, compressLane]
      rw [h1, Hms, hB64, List.append_assoc]
    rw [hnode]
    wp_for_post
    have hj1' : sint.Z (j + W64 1) = sint.Z j + 1 := by word
    have hj1 : (sint.Z (j + W64 1)).toNat = jn + 1 := by omega
    have hout : (array.mk 4 (compressOuts pre lv jn) : GoArray node 4).arr.set (jn : Int).toNat
        (compressLane pre hd (tl[jn]'(by omega)).arr) = compressOuts pre lv (jn + 1) := by
      simp only [Int.toNat_natCast]
      exact compressOuts_succ pre lv jn (by simp [hlv, htl]; omega) (by simp [hlv, hol]; omega)
    rw [hout]
    iframe
    iexists j + W64 1, j, B, st', d2, pre ++ List.take 64 B
    rw [hj1]
    iframe
    ipureintro
    refine ⟨by omega, by omega, ?_, hBl, Hd2⟩
    rw [hB, List.append_assoc, List.take_left' (by simp; omega), Hbf16]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    obtain ⟨Hj0, Hjc, Hbf16, Hbfl, Habs⟩ := Hinv
    have hcz : sint.Z (W64 (count : Int)) = (count : Int) := by
      have : (count : Int) < 2 ^ 63 := by omega
      word
    rw [hcz] at hlt
    have hjc : (sint.Z j).toNat = count := by omega
    rw [hjc]
    ihave lanes : iprop(L ↦ compressLanes pre lv count) $$ [head tail out]
    · iapply typedPointsto_combine _ _ _ Hln
      simp only [TypedPointsto.typedPointstoDef, compressLanes, hlv]
      iframe
    iapply HΦ
    isplitr [Hp]
    · iexists array.mk 640 bf, st
      iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    · iexists m, p, d'
      iframe
      ipureintro
      exact ⟨rfl, Habs⟩

end
end ShrincsGo
end Perennial
