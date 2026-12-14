import BtcLean.Crypto.Shrincs.Layout.Key
/-!
  # The reference verifier accepts signatures from every layout

  btcd's FXMSS verifier is the reference's: it recomputes a root from one
  leaf, its position and its authentication path, and compares it with
  `sf_root`. This module proves that the reference's `shrincsVerify`
  accepts every signature that a key of any valid layout and any mode
  returns (`Layout/Key`), so a layout made with `Join`, the closing-leaf
  layout of a Lightning channel's keys, and a one-sided key need no
  verifier of their own. It also gives every signature's size.

  Checked claims:
  - `merkleAuthRoot_layoutAuthPath`: climbing the authentication path of the
    leaf that a counter selects, from that leaf's WOTS+C public key, reaches
    the layout's root.
  - `shrincsVerify_sign`: for a key that `LayoutKey.generate` returns, every
    signature `LayoutKey.sign` returns verifies under the key's public key,
    by the reference's `shrincsVerify`, on either path and in every mode.
  - `sign_length_stateful`, `signStateless_length`: a stateful signature by
    the leaf at depth `d` is `531 + ceil(min(d, 64) / 8) + 16 d` bytes, and a
    stateless one is 5,777.
  - `sign_header`: a stateful signature starts with its leaf's height, 16
    bytes of `R` and its leaf's index, so it names the leaf that made it.
  - `shrincsSign_length_stateful`, `shrincsSign_length_stateless`: the same
    sizes for the reference's own `shrincsSign`.
-/

namespace BtcLean.Shrincs

open Layout

/-- **Climbing the path reaches the root.** For a valid layout and a counter
up to its last leaf, climbing the authentication path of the selected leaf
`(index, depth)` from its WOTS+C public key, through the FXMSS addresses
above it, gives the layout's root. -/
theorem merkleAuthRoot_layoutAuthPath (leafPk : Nat → Nat → List UInt8)
    (hleaf : ∀ i d, (leafPk i d).length = 16) (pkSeed : List UInt8) (t : Layout)
    (hv : t.valid = true) (ctr : Nat) (hctr : ctr ≤ t.last) (hdepth : t.depth ≤ fxmssHeight) :
    merkleAuthRoot pkSeed (fun h i => .fxmssTree (fxmssHeight - (t.leafAt ctr 0 0).2 + h) i)
        (t.leafAt ctr 0 0).1
        (layoutAuthPath leafPk pkSeed t (t.leafAt ctr 0 0).1 (t.leafAt ctr 0 0).2)
        (leafPk (t.leafAt ctr 0 0).1 (t.leafAt ctr 0 0).2) (t.leafAt ctr 0 0).2 =
      layoutRoot leafPk pkSeed t 0 0 := by
  obtain ⟨L, idx, heq, hL, -, hidx, -, hleafL, hanc⟩ := leafAt_spec t hv ctr 0 0 hctr
  simp only [Nat.zero_mul, Nat.zero_add] at heq
  rw [heq]
  dsimp only
  have h := merkleAuthRoot_concat pkSeed (fun h i => .fxmssTree (fxmssHeight - L + h) i)
    (fun k j => layoutNodeAt leafPk pkSeed t (L - k) j) idx L
    (fun _ _ => layoutRoot_length hleaf ..) (fun k hk => by
      have hD := hanc (L - (k + 1)) (by omega)
      rw [show L - (L - (k + 1)) = k + 1 by omega] at hD
      simp only [layoutNodeAt]
      rw [layoutRoot_internal _ _ hD, show L - (k + 1) + 1 = L - k by omega,
        show L - k = (L - (k + 1)) + 1 by omega, sub, sub]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
        show (2 * (idx >>> (k + 1)) + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by omega,
        show (2 * (idx >>> (k + 1)) + 1) / 2 = idx >>> (k + 1) by omega]
      congr 2
      omega)
  have hleft : layoutNodeAt leafPk pkSeed t (L - 0) idx = leafPk idx L := by
    simp only [Nat.sub_zero, layoutNodeAt]
    exact layoutRoot_leaf _ _ hleafL _ _
  have hright : layoutNodeAt leafPk pkSeed t (L - L) (idx >>> L) =
      layoutRoot leafPk pkSeed t 0 0 := by
    rw [Nat.sub_self, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hidx]
    rfl
  rw [hleft, hright] at h
  exact h

/-- A key's roots and seeds are 16 bytes. -/
theorem generate_lengths {seed : List UInt8} {t : Layout} {mode : Mode} {k : LayoutKey}
    (h : LayoutKey.generate seed t mode = some k) :
    k.skSeed.length = 16 ∧ k.skPrf.length = 16 ∧ k.pkSeed.length = 16 ∧ k.slRoot.length = 16 ∧
      k.sfRoot.length = 16 := by
  unfold LayoutKey.generate at h
  split at h
  · cases h
  · rename_i hc
    have h48 : seed.length = 48 := by
      by_contra h'; exact hc (Or.inl h')
    cases h
    refine ⟨Mode.skSeed_length _ (slice_length (by omega)), slice_length (by omega),
      slice_length (by omega), ?_, ?_⟩
    · dsimp only; split <;> simp [xmssNode_length, Mode.disabledRoot, zeros, replicate]
    · dsimp only
      split
      · exact layoutRoot_length (LayoutKey.leafPk_length _ _ _) ..
      · simp [Mode.disabledRoot, zeros, replicate]

/-- What `generate` stores, for a key it returns: the layout is valid and the
roots of the enabled paths are the trees' roots. -/
theorem generate_spec {seed : List UInt8} {t : Layout} {mode : Mode} {k : LayoutKey}
    (h : LayoutKey.generate seed t mode = some k) :
    k.layout = t ∧ k.mode = mode ∧ t.valid = true ∧
      (mode.stateful = true →
        k.sfRoot = layoutRoot (LayoutKey.leafPk k.leafSeed k.pkSeed t) k.pkSeed t 0 0) ∧
      (mode.stateless = true →
        k.slRoot = xmssNode k.skSeed 0 sphxXmssHeight k.pkSeed (sphxLayerCount - 1) 0) := by
  unfold LayoutKey.generate at h
  split at h
  · cases h
  · rename_i hc
    cases h
    refine ⟨rfl, rfl, by simpa using fun h' => hc (Or.inr h'), fun hs => by simp [hs],
      fun hs => by simp [hs]⟩

/-- A stateful signature of a generated key at the leaf a counter selects is
`leaf_height ‖ R ‖ leaf_index ‖ fx`, where `fx` has the FXMSS part's length
and the reference's `fxmss_pubkey_from_sig` recovers `sf_root` from it. -/
theorem signStateful_spec {seed message ctx : List UInt8} {t : Layout} {mode : Mode}
    {k : LayoutKey} {ctr idx L : Nat} {sig : List UInt8}
    (hgen : LayoutKey.generate seed t mode = some k) (hst : mode.stateful = true)
    (hctr : ctr ≤ t.last) (hsel : t.leafAt ctr 0 0 = (idx, L))
    (h : k.signStateful message ctx idx L = .ok sig) :
    ∃ r fx, sig = toBytesBE 1 (fxmssHeight - L) ++ r ++ toBytesBE (leafIndexSize L) idx ++ fx ∧
      r = prfMsgSf k.skPrf k.pkSeed (fxmssHeight - L) idx
        (contextPrefix ctx ++ k.slRoot ++ message) ∧
      fx.length = 2 + wotsCChainsSize + L * 16 ∧
      fxmssPubkeyFromSig idx (fxmssHeight - L) fx
        (hMsgSf r k.pkSeed k.sfRoot (fxmssHeight - L) idx
          (contextPrefix ctx ++ k.slRoot ++ message)) k.pkSeed = some k.sfRoot := by
  obtain ⟨hlay, -, hv, hsf, -⟩ := generate_spec hgen
  subst hlay
  have hdepth := valid_depth_le hv
  obtain ⟨L', idx', heq, hL, -, hidx, -, -, -⟩ := leafAt_spec k.layout hv ctr 0 0 hctr
  simp only [Nat.zero_mul, Nat.zero_add] at heq
  have hroot := merkleAuthRoot_layoutAuthPath (LayoutKey.leafPk k.leafSeed k.pkSeed k.layout)
    (LayoutKey.leafPk_length _ _ _) k.pkSeed k.layout hv ctr hctr hdepth
  rw [hsel] at hroot heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  dsimp only at hroot
  unfold LayoutKey.signStateful at h
  dsimp only at h
  generalize hr : prfMsgSf k.skPrf k.pkSeed (fxmssHeight - L) idx
    (contextPrefix ctx ++ k.slRoot ++ message) = r at h
  have hsec : ∀ i, (wotsCSecret k.leafSeed k.pkSeed k.layout.shape k.layout.depth
      (fxmssHeight - L) idx i).length = 16 := fun i => wotsCSecret_length ..
  cases hw : layoutWotsCSign (hMsgSf r k.pkSeed k.sfRoot (fxmssHeight - L) idx
      (contextPrefix ctx ++ k.slRoot ++ message)) (wotsCSecret k.leafSeed k.pkSeed k.layout.shape
      k.layout.depth (fxmssHeight - L) idx) k.pkSeed (fxmssHeight - L) idx with
  | error e => rw [hw] at h; cases h
  | ok w =>
    rw [hw] at h
    cases h
    have hwlen := layoutWotsCSign_length hsec hw
    refine ⟨r, w ++ layoutAuthPath (LayoutKey.leafPk k.leafSeed k.pkSeed k.layout) k.pkSeed
      k.layout idx L, rfl, rfl, ?_, ?_⟩
    · rw [List.length_append, hwlen, layoutAuthPath_length (LayoutKey.leafPk_length _ _ _)]; ring
    · unfold fxmssPubkeyFromSig
      dsimp only
      rw [slice_append_of_length hwlen, slice_append_rest hwlen (by simp [hwlen]),
        wotsCPubkeyFromSig_layoutWotsCSign hsec hw, show fxmssHeight - (fxmssHeight - L) = L by
          omega]
      simp only [Option.some.injEq]
      rw [hsf hst, ← hroot]
      rfl

/-- **The reference verifier accepts every layout's signatures.** For a key
that `LayoutKey.generate` returns from a seed, a valid layout and a mode,
every signature that `LayoutKey.sign` returns verifies under the key's public
key by the reference's `shrincsVerify`: stateful signatures from any leaf of
any layout, joined layouts and one-sided keys included, and stateless
signatures. -/
theorem shrincsVerify_sign {seed message ctx sig : List UInt8} {t : Layout} {mode : Mode}
    {k : LayoutKey} {ctr : Option Nat} (hgen : LayoutKey.generate seed t mode = some k)
    (h : k.sign message ctx ctr = .ok sig) :
    shrincsVerify message sig ctx k.pubkey = true := by
  obtain ⟨hskSeed, hskPrf, hpkSeed, hslLen, hsfLen⟩ := generate_lengths hgen
  obtain ⟨hlay, hmode, hv, hsf, hsl⟩ := generate_spec hgen
  have hpk : k.pubkey.length = 48 := by simp [LayoutKey.pubkey, hpkSeed, hslLen, hsfLen]
  have p0 : slice k.pubkey 0 16 = k.pkSeed :=
    slice_eq_of_eq_append (a := []) (b := k.slRoot ++ k.sfRoot)
      (by simp only [LayoutKey.pubkey, List.append_assoc, List.nil_append]) rfl (by simp [hpkSeed])
  have p1 : slice k.pubkey 16 32 = k.slRoot :=
    slice_eq_of_eq_append (a := k.pkSeed) (b := k.sfRoot) rfl hpkSeed (by simp [hslLen])
  have p2 : slice k.pubkey 32 48 = k.sfRoot :=
    slice_eq_of_eq_append (a := k.pkSeed ++ k.slRoot) (b := []) (by simp [LayoutKey.pubkey])
      (by simp [hpkSeed, hslLen]) (by simp [hsfLen])
  unfold LayoutKey.sign at h
  split at h
  · cases h
  rename_i hctx
  dsimp only at h
  split at h
  · cases h
  rename_i hdis
  -- The stateless path, shared by the two branches that take it.
  have stateless : k.mode.stateless = true → k.signStateless message ctx = sig →
      shrincsVerify message sig ctx k.pubkey = true := by
    intro hs hsig
    subst hsig
    unfold shrincsVerify
    rw [ite_eq_right (fun h => absurd hpk h), ite_eq_right (by omega)]
    dsimp only
    rw [p0, p1, p2]
    simp only [LayoutKey.signStateless, show toBytesBE 1 fxmssHeight = [255] from rfl,
      List.singleton_append, show UInt8.toNat 255 = fxmssHeight from rfl, ↓reduceIte]
    exact slhDsaVerify_slhDsaSign _ _ _ _ _ _ _ (hsl (hmode ▸ hs))
  split at h
  · rename_i index depth hsel
    -- A counter selected the leaf.
    obtain ⟨c, rfl⟩ : ∃ c, ctr = some c := by
      cases ctr with
      | none => simp at hsel
      | some c => exact ⟨c, rfl⟩
    simp only at hsel
    have hst : mode.stateful = true := by
      rw [← hmode]; simpa using hdis
    unfold Layout.leaf at hsel
    split at hsel
    · cases hsel
    rename_i hnot
    simp only [Option.some.injEq] at hsel
    have hctr : c ≤ t.last := by rw [← hlay]; omega
    have hdepth0 : k.layout.depth ≠ 0 := by omega
    rw [hlay] at hsel hdepth0
    obtain ⟨L, idx, heq, hL, hpos, hidx, hidx64, -, -⟩ := leafAt_spec t hv c 0 0 hctr
    simp only [Nat.zero_mul, Nat.zero_add] at heq
    rw [hsel] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have h1' : idx = index := h1.symm
    have h2' : L = depth := h2.symm
    subst h1' h2'
    obtain ⟨r, fx, rfl, hr, hfx, hroot⟩ := signStateful_spec hgen hst hctr hsel h
    have hpos := hpos hdepth0
    have hdepth := valid_depth_le hv
    have hh : fxmssHeight - L < fxmssHeight := by simp only [fxmssHeight] at hdepth ⊢; omega
    have hrLen : r.length = 16 := hr ▸ prfMsgSf_length ..
    have hL' : fxmssHeight - (fxmssHeight - L) = L := by omega
    have hstate := shrincsVerifyStateful_append (message := message) (ctx := ctx)
      (slRoot := k.slRoot) hh hrLen ?_ (fun _ => by rw [hL']; exact hidx)
      (by rw [hL']; exact hfx) hroot
    · have hcons : toBytesBE 1 (fxmssHeight - L) ++ r ++ toBytesBE (leafIndexSize L) idx ++ fx =
          UInt8.ofNat (fxmssHeight - L) :: (r ++ toBytesBE (leafIndexSize L) idx ++ fx) := by
        simp [toBytesBE]
      have hto : (UInt8.ofNat (fxmssHeight - L)).toNat = fxmssHeight - L := by
        simp only [fxmssHeight] at hh ⊢
        simp only [UInt8.toNat_ofNat']
        omega
      rw [hL'] at hstate
      unfold shrincsVerify
      rw [ite_eq_right (fun h => absurd hpk h), ite_eq_right (by omega)]
      dsimp only
      rw [p0, p1, p2, hcons]
      dsimp only
      rw [hto, ite_eq_right (by simp only [fxmssHeight] at hh ⊢; omega), ← hcons]
      exact hstate
    · rw [hL']
      have hmin : idx < 2 ^ min L fxmssIndexBits := by
        rcases Nat.le_total L fxmssIndexBits with h | h
        · rwa [Nat.min_eq_left h]
        · rwa [Nat.min_eq_right h]
      refine lt_of_lt_of_le hmin (Nat.pow_le_pow_right (by omega) ?_)
      simp only [leafIndexSize, ceilDiv]
      omega
  · split at h
    · rename_i hs
      cases h
      exact stateless hs rfl
    · cases h

/-- **Stateful size.** A stateful signature by the leaf at depth `d` that a
counter selects is `531 + ceil(min(d, 64) / 8) + 16 d` bytes. -/
theorem sign_length_stateful {seed message ctx sig : List UInt8} {t : Layout} {mode : Mode}
    {k : LayoutKey} {c index depth : Nat} (hgen : LayoutKey.generate seed t mode = some k)
    (hleaf : t.leaf c = some (index, depth))
    (h : k.sign message ctx (some c) = .ok sig) :
    sig.length = 531 + leafIndexSize depth + 16 * depth := by
  obtain ⟨hlay, -, -, -, -⟩ := generate_spec hgen
  unfold LayoutKey.sign at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  rw [hlay, hleaf] at h
  dsimp only at h
  unfold LayoutKey.signStateful at h
  dsimp only at h
  split at h
  · cases h
  · rename_i w hw
    cases h
    have hwlen := layoutWotsCSign_length (fun i => wotsCSecret_length ..) hw
    simp only [List.length_append, toBytesBE_length, prfMsgSf_length, hwlen,
      layoutAuthPath_length (LayoutKey.leafPk_length _ _ _)]
    have := wotsCChainCount_eq.2
    omega

/-- **A stateful signature names its leaf.** A stateful signature by the leaf
at `(index, depth)` that a counter selects starts with the leaf's height
`255 - depth`, then 16 bytes of `R`, then the index in `leafIndexSize depth`
big-endian bytes: the fields a channel checks to tell leaves apart. -/
theorem sign_header {seed message ctx sig : List UInt8} {t : Layout} {mode : Mode}
    {k : LayoutKey} {c index depth : Nat} (hgen : LayoutKey.generate seed t mode = some k)
    (hleaf : t.leaf c = some (index, depth))
    (h : k.sign message ctx (some c) = .ok sig) :
    ∃ r rest, sig = toBytesBE 1 (fxmssHeight - depth) ++ r ++
      toBytesBE (leafIndexSize depth) index ++ rest ∧ r.length = 16 := by
  obtain ⟨hlay, -, -, -, -⟩ := generate_spec hgen
  unfold LayoutKey.sign at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  rw [hlay, hleaf] at h
  dsimp only at h
  unfold LayoutKey.signStateful at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact ⟨_, _, rfl, prfMsgSf_length ..⟩

/-- **Stateless size.** Every stateless signature is 5,777 bytes. -/
theorem signStateless_length (k : LayoutKey) (message ctx : List UInt8) :
    (k.signStateless message ctx).length = 5777 := by
  simp [LayoutKey.signStateless, slhDsaSign_length, sphxSignatureSize_eq]

/-- **Stateful size, for the reference.** A signature by the reference's
`shrincsSign` at the leaf `(index, height)` that the counter selects is
`531 + ceil(min(d, 64) / 8) + 16 d` bytes, for the leaf's depth
`d = 255 - height`. -/
theorem shrincsSign_length_stateful {message ctx seckey sig : List UInt8} {c index height : Nat}
    {optRand : Option (List UInt8)} (hsk : seckey.length = 82)
    (hleaf : shrincsSfLeafSelect (slice seckey 64 66) (some c) = some (index, height))
    (h : shrincsSign message ctx seckey (some c) optRand = .ok sig) :
    sig.length = 531 + leafIndexSize (fxmssHeight - height) + 16 * (fxmssHeight - height) := by
  unfold shrincsSign at h
  dsimp only at h
  have hstruct : (slice seckey 64 66).length = 2 := slice_length (by omega)
  match hs : slice seckey 64 66, hstruct with
  | [treeShape, treeDepth], _ =>
    rw [hs] at h hleaf
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    rw [hleaf] at h
    dsimp only at h
    cases hf : fxmssSign (hMsgSf (prfMsgSf (slice seckey 16 32) (slice seckey 32 48) height index
        (contextPrefix ctx ++ slice seckey 48 64 ++ message)) (slice seckey 32 48)
        (slice seckey 66 82) height index (contextPrefix ctx ++ slice seckey 48 64 ++ message))
        (slice seckey 0 16) index height (slice seckey 32 48)
        (decide (treeShape.toNat = fxmssShapeBalanced)) treeDepth.toNat with
    | error e => rw [hf] at h; cases h
    | ok fx =>
      rw [hf] at h
      cases h
      have := fxmssSign_length hf
      simp only [List.length_append, toBytesBE_length, prfMsgSf_length, this]
      have := wotsCChainCount_eq.2
      omega

/-- **Stateless size, for the reference.** A signature by the reference's
`shrincsSign` when no leaf is selected is 5,777 bytes. -/
theorem shrincsSign_length_stateless {message ctx seckey sig : List UInt8} {ctr : Option Nat}
    {optRand : Option (List UInt8)} (hsk : seckey.length = 82)
    (hleaf : shrincsSfLeafSelect (slice seckey 64 66) ctr = none)
    (h : shrincsSign message ctx seckey ctr optRand = .ok sig) : sig.length = 5777 := by
  unfold shrincsSign at h
  dsimp only at h
  have hstruct : (slice seckey 64 66).length = 2 := slice_length (by omega)
  match hs : slice seckey 64 66, hstruct with
  | [treeShape, treeDepth], _ =>
    rw [hs] at h hleaf
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    rw [hleaf] at h
    cases h
    simp [slhDsaSign_length, sphxSignatureSize_eq]

end BtcLean.Shrincs
