import Shrincs.Compress

/-!
  # The hasher's lanes as a whole-hasher assertion

  `forsPubKeyFromSig` climbs four FORS trees at a time: it writes the lanes of
  `t.lanes` through the pointer `l := &t.lanes` and compresses them with
  `t.compress(count)`, which needs the whole hasher. `hasherLanesRep marshaled t
  pkSeed lv` is `hasherRep` with the lanes' contents `lv` made visible, so the
  loops carry one assertion that `setPrefix`, `set` and `compress` each turn
  into the next. Reading an output node goes through `hasherLanesRep_out`,
  which lends out the points-to of the `out` array.

  `compressLane_hashH` is the two-node analogue of `compressLane_hashF`: with
  the head `setPrefix` writes and the tail `set` writes for two nodes, a lane
  computes the spec's `hashH`. A 54-byte message after the `pk_seed` block
  still fits one block, so the lane's single compression is the whole hash.

  Checked claims:
  - `compressLane_hashH`: a lane whose tail holds the words `c < 2^16` and `j`
    and two 16-byte nodes `x`, `y` outputs `hashH pkSeed adr (x ++ y)` for any
    address `adr` serializing as `pack h i ty w1 c j`.
  - `hasherRep_lanes`, `hasherLanesRep_rep`: `hasherRep` is `hasherLanesRep`
    for some lanes.
  - `wpSetPrefixRep`, `wpLanesSetNilRep`, `wpLanesSetRep`, `wpCompressRep`:
    `setPrefix`, `set` and `compress` on a `hasherLanesRep`.
  - `hasherLanesRep_out`: a `hasherLanesRep` lends out its `out` array.
  - `hasherLanesRep_len`: the lanes hold a 16-byte head, four tails and four
    outputs, and `pkSeed` is 16 bytes.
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

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- With `pre = pk_seed ++ 0^48` for a 16-byte `pk_seed`, the head set to the
first 16 bytes of `pack h i ty w1 0 0`, and the tail holding the big-endian
words `c < 2^16` and `j`, two 16-byte nodes `x` and `y`, and the padding of a
54-byte message, the node `compressLane` returns holds `hashH pkSeed adr (x ++
y)` for any address `adr` that serializes as `pack h i ty w1 c j`. -/
theorem compressLane_hashH (pkSeed : List UInt8) (hpk : pkSeed.length = 16)
    (h i ty w1 c j : Nat) (x y : List UInt8) (hc : c < 2 ^ 16) (hx : x.length = 16)
    (hy : y.length = 16) (adr : BtcLean.Shrincs.Address)
    (hadr : adr.toBytes = BtcLean.Shrincs.Address.pack h i ty w1 c j) :
    (compressLane (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48))
        (ofU8 ((BtcLean.Shrincs.Address.pack h i ty w1 0 0).take 16))
        (ofU8 (BtcLean.Shrincs.toBytesBE 2 c ++ BtcLean.Shrincs.toBytesBE 4 j ++ x ++ y) ++
          padTail 54)).arr =
      ofU8 (BtcLean.Shrincs.hashH pkSeed adr (x ++ y)) := by
  have hp := ShrincsLanes.laneTail_pack h i ty w1 c j (x ++ y) hc
  simp only [ShrincsLanes.laneTail, ← List.append_assoc] at hp
  have key := List.append_cancel_right hp
  have hpre := seedBlock_length pkSeed hpk
  have hm : (ofU8 (adr.toBytes ++ (x ++ y))).length = 54 := by
    simp [ofU8, BtcLean.Shrincs.Address.toBytes_length, hx, hy]
  have hd := digest_padded (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48))
    (ofU8 (adr.toBytes ++ (x ++ y))) hpre (by omega)
  rw [hm] at hd
  simp only [compressLane]
  rw [show ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++
      ofU8 ((BtcLean.Shrincs.Address.pack h i ty w1 0 0).take 16) ++
      (ofU8 (BtcLean.Shrincs.toBytesBE 2 c ++ BtcLean.Shrincs.toBytesBE 4 j ++ x ++ y) ++
        padTail 54) =
      ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ ofU8 (adr.toBytes ++ (x ++ y)) ++
        padTail 54 by
    rw [hadr, ← List.append_assoc _ x y, ← key]
    simp only [List.append_assoc, ofU8, List.map_append], hd]
  rw [show ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ ofU8 (adr.toBytes ++ (x ++ y)) =
      ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ (x ++ y)) by
    simp only [ofU8, ← List.map_append, List.append_assoc], sha256_go]
  simp only [BtcLean.Shrincs.hashH, ofU8, List.map_take]

/-- **`t` is a hasher keyed to `pkSeed` with lanes `lv`**: `hasherRep` with
the contents of `t.lanes` fixed to `lv`. -/
noncomputable abbrev hasherLanesRep (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) (lv : lanes) : IProp GF :=
  iprop(∃ (v : hasher) (ii : GoInterfaceOk) (bs : List w8),
    t ↦ v ∗ ⌜v.lanes' = lv⌝ ∗ ⌜DigestFields v ii⌝ ∗ sha256Digest ii bs ∗
    ⌜marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) v.midstate'.arr⌝ ∗
    ⌜pkSeed.length = 16⌝)

/-- A hasher keyed to `pkSeed` has some lanes `lv`. -/
theorem hasherRep_lanes (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) :
    hasherRep (GF := GF) marshaled t pkSeed ⊢ ∃ lv, hasherLanesRep marshaled t pkSeed lv := by
  iintro ⟨%v, %ii, %bs, Ht, %hf, Hdig, %hms, %hpk⟩
  iexists v.lanes', v, ii, bs
  iframe
  ipureintro; exact ⟨rfl, hf, hms, hpk⟩

/-- A hasher keyed to `pkSeed` with lanes `lv` is a hasher keyed to
`pkSeed`. -/
theorem hasherLanesRep_rep (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) (lv : lanes) :
    hasherLanesRep (GF := GF) marshaled t pkSeed lv ⊢ hasherRep marshaled t pkSeed := by
  iintro ⟨%v, %ii, %bs, Ht, -, %hf, Hdig, %hms, %hpk⟩
  iexists v, ii, bs
  iframe
  ipureintro; exact ⟨hf, hms, hpk⟩

/-- A hasher with lanes `lv` lends out the points-to of its `out` array,
holding `lv.out'`, and is whole again when it is returned. -/
theorem hasherLanesRep_out (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) (lv : lanes) :
    hasherLanesRep (GF := GF) marshaled t pkSeed lv ⊢
      t.[hasher, go!"lanes"].[lanes, go!"out"] ↦ lv.out' ∗
        (t.[hasher, go!"lanes"].[lanes, go!"out"] ↦ lv.out' -∗
          hasherLanesRep marshaled t pkSeed lv) := by
  iintro ⟨%v, %ii, %bs, Ht, %hl, %hf, Hdig, %hms, %hpk⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  ihave %Hln := typedPointsto_not_null _ _ _ $$ lanes
  iStructNamed lanes
  subst hl
  iframe out
  iintro out
  iexists v, ii, bs
  iframe
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
    iapply typedPointsto_combine _ _ _ Hln
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · ipureintro; exact ⟨rfl, hf, hms, hpk⟩

/-- A hasher keyed to `pkSeed` with lanes `lv` holds a 16-byte head, four
tails and four outputs, and `pkSeed` is 16 bytes. -/
theorem hasherLanesRep_len (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) (lv : lanes) :
    hasherLanesRep (GF := GF) marshaled t pkSeed lv ⊢
      ⌜lv.head'.arr.length = 16 ∧ lv.tail'.arr.length = 4 ∧ lv.out'.arr.length = 4 ∧
        pkSeed.length = 16⌝ := by
  iintro ⟨%v, %ii, %bs, Ht, %hl, -, -, -, %hpk⟩
  obtain ⟨vw, vr, vs, vm, vb, vst, vch, ⟨⟨hd⟩, ⟨tl⟩, ⟨ou⟩⟩⟩ := v
  subst hl
  iStructNamed Ht
  iStructNamed lanes
  ihave %h1 := array_len _ _ _ _ $$ head
  ihave %h2 := array_len _ _ _ _ $$ tail
  ihave %h3 := array_len _ _ _ _ $$ out
  ipureintro
  exact ⟨by omega, by omega, by omega, hpk⟩

/-- `setPrefix(adrs)` on the lanes of a hasher with lanes `lv` sets the head to
the first 16 bytes of the address and keeps the hasher's other state. -/
theorem wpSetPrefixRep (K : ShrincsCode) (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) (lv : lanes) (adrs : Loc) (a : List w8) (da : DFrac)
    (ha : a.length = 22) :
    {{ (hasherLanesRep marshaled t pkSeed lv ∗
        adrs ↦{da} (array.mk 22 a : GoArray w8 22) : IProp GF) }}
      (App (Val (t.[hasher, go!"lanes"] @!! go.GoType.PointerType lanes.ty @!! go!"setPrefix"))
        (Val #adrs))
    {{ RET #(); hasherLanesRep marshaled t pkSeed { lv with head' := array.mk 16 (a.take 16) } ∗
        adrs ↦{da} (array.mk 22 a : GoArray w8 22) }} := by
  have := K.hasher_type
  iintro %Φ ⟨⟨%v, %ii, %bs, Ht, %hl, %hf, Hdig, %hms, %hpk⟩, Ha⟩ HΦ
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  subst hl
  wp_apply wpSetPrefix K _ v.lanes' adrs a da ha $$ [lanes Ha] as ⟨lanes, Ha⟩
  · iframe
  iapply HΦ
  iframe
  iexists { v with lanes' := { v.lanes' with head' := array.mk 16 (a.take 16) } }, ii, bs
  iframe
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · ipureintro; exact ⟨rfl, hf, hms, hpk⟩

/-- `set(i, word2, word3, left, nil)` on the lanes of a hasher with lanes `lv`,
for lane `i < 4` and a 16-byte node `x` at `left`, sets tail `i` to
`ShrincsLanes.laneTail word2 word3 x`, keeps the hasher's other state and gives
the node back. -/
theorem wpLanesSetNilRep (K : ShrincsCode) (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) (lv : lanes) (i : Nat) (hi : i < 4) (word2 : w16) (word3 : w32)
    (left : Loc) (x : List UInt8) (dl : DFrac) (hx : x.length = 16) :
    {{ (hasherLanesRep marshaled t pkSeed lv ∗
        left ↦{dl} (array.mk 16 (ofU8 x) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App
        (Val (t.[hasher, go!"lanes"] @!! go.GoType.PointerType lanes.ty @!! go!"set"))
        (Val #(W64 (i : Int)))) (Val #word2)) (Val #word3)) (Val #left)) (Val #(null : Loc)))
    {{ RET #(); hasherLanesRep marshaled t pkSeed { lv with tail' := array.mk 4 (lv.tail'.arr.set i
          (array.mk 48 (ShrincsLanes.laneTail word2.toNat word3.toNat x))) } ∗
        left ↦{dl} (array.mk 16 (ofU8 x) : GoArray w8 16) }} := by
  have := K.hasher_type
  iintro %Φ ⟨⟨%v, %ii, %bs, Ht, %hl, %hf, Hdig, %hms, %hpk⟩, Hleft⟩ HΦ
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  subst hl
  wp_apply wpLanesSetNil K _ v.lanes' i hi word2 word3 left x dl hx $$ [lanes Hleft]
    as ⟨lanes, Hleft⟩
  · iframe
  iapply HΦ
  iframe
  iexists { v with lanes' := { v.lanes' with tail' := array.mk 4 (v.lanes'.tail'.arr.set i
    (array.mk 48 (ShrincsLanes.laneTail word2.toNat word3.toNat x))) } }, ii, bs
  iframe
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · ipureintro; exact ⟨rfl, hf, hms, hpk⟩

/-- `set(i, word2, word3, left, right)` on the lanes of a hasher with lanes
`lv`, for lane `i < 4` and 16-byte nodes `x` at `left` and `y` at `right`, sets
tail `i` to the big-endian `word2` and `word3`, `x`, `y` and the padding of a
54-byte message, keeps the hasher's other state and gives both nodes back. -/
theorem wpLanesSetRep (K : ShrincsCode) (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) (lv : lanes) (i : Nat) (hi : i < 4) (word2 : w16) (word3 : w32)
    (left : Loc) (x : List UInt8) (dl : DFrac) (right : Loc) (y : List UInt8) (dr : DFrac)
    (hx : x.length = 16) (hy : y.length = 16) :
    {{ (hasherLanesRep marshaled t pkSeed lv ∗
        left ↦{dl} (array.mk 16 (ofU8 x) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 y) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App
        (Val (t.[hasher, go!"lanes"] @!! go.GoType.PointerType lanes.ty @!! go!"set"))
        (Val #(W64 (i : Int)))) (Val #word2)) (Val #word3)) (Val #left)) (Val #right))
    {{ RET #(); hasherLanesRep marshaled t pkSeed { lv with tail' := array.mk 4 (lv.tail'.arr.set i
          (array.mk 48 (ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
            BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x ++ y) ++ padTail 54))) } ∗
        left ↦{dl} (array.mk 16 (ofU8 x) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 y) : GoArray w8 16) }} := by
  have := K.hasher_type
  iintro %Φ ⟨⟨%v, %ii, %bs, Ht, %hl, %hf, Hdig, %hms, %hpk⟩, Hleft, Hright⟩ HΦ
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  subst hl
  wp_apply wpLanesSet K _ v.lanes' i hi word2 word3 left x dl right y dr hx hy
    $$ [lanes Hleft Hright] as ⟨lanes, Hleft, Hright⟩
  · iframe
  iapply HΦ
  iframe
  iexists { v with lanes' := { v.lanes' with tail' := array.mk 4 (v.lanes'.tail'.arr.set i
    (array.mk 48 (ofU8 (BtcLean.Shrincs.toBytesBE 2 word2.toNat ++
      BtcLean.Shrincs.toBytesBE 4 word3.toNat ++ x ++ y) ++ padTail 54))) } }, ii, bs
  iframe
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · ipureintro; exact ⟨rfl, hf, hms, hpk⟩

/-- `compress(count)` on a hasher keyed to `pkSeed` with lanes `lv`, for
`count ≤ 4`, leaves the lanes `compressLanes (pkSeed ‖ 0^48) lv count`: the
first `count` outputs are the lanes' nodes and the rest are unchanged. -/
theorem wpCompressRep (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8) (lv : lanes)
    (count : Nat) (hcount : count ≤ 4) :
    {{ (sha256Pkg ∗ hasherLanesRep marshaled t pkSeed lv : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"compress"))
        (Val #(W64 (count : Int))))
    {{ RET #(); hasherLanesRep marshaled t pkSeed
        (compressLanes (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) lv count) }} := by
  iintro %Φ ⟨#Hpkg, ⟨%v, %ii, %bs, Ht, %hl, %hf, Hdig, %hms, %hpk⟩⟩ HΦ
  wp_apply wpCompress H.code H.sha H.generic marshaled H.unmarshal H.append t v ii bs _ count
      hf hms (seedBlock_length pkSeed hpk) hcount
      $$ [Ht Hdig] as ⟨⟨%bf, %st, Ht⟩, ⟨%bs', Hdig⟩⟩
  · iframe
  iapply HΦ
  iexists _, ii, bs'
  iframe
  subst hl
  ipureintro; exact ⟨rfl, hf, hms, hpk⟩

end
end ShrincsGo
end Perennial
