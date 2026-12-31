import Shrincs.KeySpec
import Shrincs.WotsSign

/-!
  # SHRINCS keys: getters, serialization and parsing

  The exported key methods and parsers of the package. `sk.PubKey()` returns
  a copy of the public key a private key holds and `sk.Structure()` its FXMSS
  structure. `pk.Serialize()` writes the 48 bytes `pkSeed ‖ slRoot ‖ sfRoot`
  that `shrincsVerify` takes as its public key, and `sk.Serialize()` the 82
  bytes `skSeed ‖ skPRF ‖ pkSeed ‖ slRoot ‖ shape ‖ depth ‖ sfRoot` of the
  spec's secret key. `ParsePublicKey` and `ParsePrivateKey` read these
  layouts back.

  Keys with the custom flag may have a variable-length tree encoding.
  The private parser proof covers the wire format for prescribed layouts
  and all non-custom shape bytes. Parsing trusts the supplied roots and
  resets the cache state. Serialization ignores the top-layer cache.

  Checked claims:
  - `wpPubKey`, `wpStructure`: the two getters return the public key, as a
    pointer to a fresh copy, and the structure the private key holds.
  - `wpPublicKeySerialize`, `wpPrivateKeySerialize`: `Serialize` returns a
    fresh slice holding the 48-byte and 82-byte layouts above.
  - `wpPublicKeySerialize_bytes`, `wpPrivateKeySerialize_of`: the public key
    `parsedPublicKey bs` serializes to `bs`, and the private key of a
    `GenerateKey` call serializes to the spec's `seckey`.
  - `wpParsePublicKey`: `ParsePublicKey(b)` returns `(nil, ErrInvalidKeySize)`
    unless `b` holds 48 bytes, and otherwise a fresh `parsedPublicKey b` with
    a nil error.
  - `wpParsePrivateKey`: `ParsePrivateKey(b)` returns `(nil,
    ErrInvalidKeySize)` unless `b` holds 82 bytes, `(nil,
    ErrInvalidStructure)` when bytes 64 and 65 are not a valid structure, and
    otherwise a fresh `parsedPrivateKey b` with a nil error.
  - `parsedPublicKey_append`, `parsedPrivateKey_append`: parsing the bytes
    `Serialize` writes gives back the key's fields.
  - `wpParsePublicKey_serialize`, `wpParsePrivateKey_serialize`: the program
    `ParsePublicKey(pk.Serialize())`, and `ParsePrivateKey(sk.Serialize())` for
    a valid structure, return fresh keys with the same serialized fields and a
    nil error. The private key starts with empty caches.
  - `parsedPrivateKey_wellFormed`: an 82-byte string parses to a key with
    16-byte fields laid out as the spec's secret key, so `wpSign`'s
    precondition holds for a key `ParsePrivateKey` returns.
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
/-- The prescribed flag is distinct from the custom tree marker. -/
theorem prescribed_ne_custom {s : Structure} (hv : validStructure s) :
    s.Shape' ≠ W8 255 := by
  intro he
  rcases hv with h | ⟨h, -⟩
  · exact (by decide : (W8 0 : w8) ≠ W8 255) (h.symm.trans he)
  · exact (by decide : (W8 1 : w8) ≠ W8 255) (h.symm.trans he)

/-- The balanced constructor rejects a depth above the 32-bit index width. -/
theorem wpBalancedInvalid (T : TreeCode) (d : w8) (hd : 32 < d.toNat) (eS : GoInterface) :
    {{ (globalAddr ErrInvalidStructure ↦□ eS : IProp GF) }}
      (App (Val (@! Balanced)) (Val #d))
    {{ RET (PairV #(zero_val Tree) #eS); True }} := by
  have := T.tree_type; have := T.treeKind_type; have := T.Balanced_unfold
  wp_start as #Hg
  wp_auto
  have hz : uint.Z (W8 32) < uint.Z d := by
    simp only [uint.Z, show (W8 32 : w8).toNat = 32 from rfl]; omega
  simp only [hz, _root_.decide_true]
  wp_auto
  iapply HΦ; itrivial

/-- Invalid structure bytes yield a zero tree and the invalid-structure error. -/
theorem wpStructureTreeInvalid (K : ShrincsCode) (T : TreeCode) (s : Structure)
    (hv : ¬ validStructure s) (eS : GoInterface) :
    {{ (globalAddr ErrInvalidStructure ↦□ eS : IProp GF) }}
      (App (Val (s @!! Structure.ty @!! go!"Tree")) (Val #()))
    {{ RET (PairV #(zero_val Tree) #eS); True }} := by
  have := K.structure_type; have := K.shape_type
  have := T.tree_type; have := T.treeKind_type
  wp_start as #Hg
  wp_auto
  have h0 : s.Shape' ≠ W8 0 := fun h => hv (.inl h)
  simp only [h0, decide_false]
  wp_auto
  by_cases h : s.Shape' = W8 1
  · simp only [h, _root_.decide_true]
    wp_auto
    wp_apply wpBalancedInvalid T s.Depth' (Nat.lt_of_not_le (fun he => hv (.inr ⟨h, he⟩))) eS
    · iexact Hg
    iapply HΦ; itrivial
  · simp only [h, decide_false]
    wp_auto
    iapply HΦ; itrivial

/-- Calling `Tree` through a structure pointer preserves the wire bytes and returns
the prescribed tree and nil for a valid structure or the zero tree and
`ErrInvalidStructure` for an invalid one. -/
theorem wpStructureTreePtr (K : ShrincsCode) (T : TreeCode) (sp : Loc) (s : Structure)
    (dq : DFrac) (eS : GoInterface) :
    {{ (sp ↦{dq} s ∗ globalAddr ErrInvalidStructure ↦□ eS : IProp GF) }}
      (App (Val (sp @!! go.GoType.PointerType Structure.ty @!! go!"Tree")) (Val #()))
    {{ RET (PairV #(if validStructure s then prescribedTree s else zero_val Tree)
          #(if validStructure s then interface.nil else eS)); sp ↦{dq} s }} := by
  have := K.structure_type; have := K.shape_type
  have := T.tree_type; have := T.treeKind_type
  wp_start as ⟨Hs, #Hg⟩
  wp_auto
  by_cases hv : validStructure s
  · wp_apply wpStructureTree K T s hv
    simp only [hv, ↓reduceIte]
    iapply HΦ; iframe
  · wp_apply wpStructureTreeInvalid K T s hv eS
    · iexact Hg
    simp only [hv, ↓reduceIte]
    iapply HΦ; iframe

omit [GooseSemantics] in
/-- A structure's points-to is its two fields' points-tos. -/
theorem structure_fields (K : ShrincsCode) (l : Loc) (v : Structure) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊣⊢
      (structFieldRef Structure go!"Shape" l ↦{dq} v.Shape' ∗
        structFieldRef Structure go!"Depth" l ↦{dq} v.Depth' ∗ ⌜l ≠ null⌝) := by
  have := K.structure_type; have := K.shape_type
  rw [typedPointsto_unseal_eq]
  simp only [typedPointstoDef]
  constructor
  · iintro ⟨⟨Ha, Hb, -⟩, %Hn⟩
    iframe
    ipureintro; exact Hn
  · iintro ⟨Ha, Hb, %Hn⟩
    isplitl
    · iframe
    · ipureintro; exact Hn

/-- `sk.PubKey()` returns a pointer to a fresh copy of the public key `v`
holds, and gives `sk`'s points-to back. -/
theorem wpPubKey (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (sk : Loc) (v : PrivateKey) (dq : DFrac) :
    {{ (sk ↦{dq} v : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"PubKey")) (Val #()))
    {{ (l : Loc), RET #l; l ↦ v.pub' ∗ sk ↦{dq} v }} := by
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type; have := K.leafSecret_type
  have := T.tree_type; have := T.treeKind_type; have := C.cache_type
  wp_start as Hsk
  wp_auto
  icases (privateKey_fields K T C _ _ _).1 $$ Hsk with
    ⟨Hsks, Hskp, Hpub, Htree, Hleaf, Hcache, Honce, Hleaves, %Hnn⟩
  wp_auto
  iapply HΦ
  iframe
  iapply (privateKey_fields K T C _ _ _).2
  iframe
  ipureintro; exact Hnn

/-- `sk.Structure()` returns the structure `v` holds, and gives `sk`'s
points-to back. -/
theorem wpStructure (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (sk : Loc) (v : PrivateKey) (dq : DFrac) (hk : v.tree'.kind' ≠ W8 2) :
    {{ (sk ↦{dq} v : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Structure")) (Val #()))
    {{ RET #(⟨v.tree'.kind', v.tree'.depth'⟩ : Structure); sk ↦{dq} v }} := by
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type; have := K.leafSecret_type
  have := T.tree_type; have := T.treeKind_type; have := C.cache_type
  wp_start as Hsk
  wp_auto
  icases (privateKey_fields K T C _ _ _).1 $$ Hsk with
    ⟨Hsks, Hskp, Hpub, Htree, Hleaf, Hcache, Honce, Hleaves, %Hnn⟩
  wp_apply wpTreeStructurePtr K T _ v.tree' dq hk $$ [Htree] as Htree
  · iframe
  iapply HΦ
  iapply (privateKey_fields K T C _ _ _).2
  iframe
  ipureintro; exact Hnn

/-- `pk.Serialize()` on a public key whose fields hold the 16-byte `pkSeed`,
`slRoot` and `sfRoot` returns a fresh slice holding the 48 bytes
`pkSeed ‖ slRoot ‖ sfRoot`, and gives `pk`'s points-to back. -/
theorem wpPublicKeySerialize (K : ShrincsCode) (pk : Loc) (pkSeed slRoot sfRoot : List UInt8)
    (dq : DFrac) (h0 : pkSeed.length = 16) (h1 : slRoot.length = 16) (h2 : sfRoot.length = 16) :
    {{ (pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot : IProp GF) }}
      (App (Val (pk @!! go.GoType.PointerType PublicKey.ty @!! go!"Serialize")) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* ofU8 (pkSeed ++ slRoot ++ sfRoot) ∗
        ownSliceCap w8 s (DFrac.own 1) ∗ pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot }} := by
  have := K.node_type; have := K.publicKey_type
  wp_start as Hpk
  wp_auto
  wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 48) (by decide) as %s0 ⟨Hs, Hcap, -⟩
  have hf := publicKey_fields (GF := GF) K pk (publicKeyOf pkSeed slRoot sfRoot) dq
  simp only [publicKeyOf] at hf ⊢
  icases hf.1 $$ Hpk with ⟨Hpks, Hslr, Hsfr, %Hpn⟩
  wp_apply wpAppendNode s0 [] _ pkSeed dq h0 $$ [Hs Hcap Hpks] as %s1 ⟨Hs, Hcap, Hpks⟩
  · iframe
  wp_apply wpAppendNode s1 _ _ slRoot dq h1 $$ [Hs Hcap Hslr] as %s2 ⟨Hs, Hcap, Hslr⟩
  · iframe
  wp_auto
  wp_apply wpAppendNode s2 _ _ sfRoot dq h2 $$ [Hs Hcap Hsfr] as %s3 ⟨Hs, Hcap, Hsfr⟩
  · iframe
  iapply HΦ
  simp only [List.nil_append]
  iframe
  iapply hf.2
  iframe
  ipureintro; exact Hpn

/-- `sk.Serialize()` on a private key whose fields hold the 16-byte `skSeed`,
`skPRF`, `pkSeed`, `slRoot`, `sfRoot` and the structure `st` returns a fresh
slice holding the 82 bytes `skSeed ‖ skPRF ‖ pkSeed ‖ slRoot ‖ shape ‖ depth ‖
sfRoot`, the spec's secret-key layout, and gives `sk`'s points-to back. -/
theorem wpPrivateKeySerialize (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) (dq : DFrac) (hv : validStructure st)
    (h0 : skSeed.length = 16) (h1 : skPrf.length = 16) (h2 : pkSeed.length = 16)
    (h3 : slRoot.length = 16) (h4 : sfRoot.length = 16) :
    {{ (sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Serialize")) (Val #()))
    {{ (s : GoSlice), RET #s;
        s ↦* ofU8 (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot) ∗
        ownSliceCap w8 s (DFrac.own 1) ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves }} := by
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type; have := K.leafSecret_type
  have := T.tree_type; have := T.treeKind_type; have := C.cache_type
  wp_start as Hsk
  wp_auto
  have hq := privateKey_fields (GF := GF) K T C sk
    (privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves) dq
  have hp := publicKey_fields (GF := GF) K (structFieldRef PrivateKey go!"pub" sk)
    (publicKeyOf pkSeed slRoot sfRoot) dq
  simp only [privateKeyMk, publicKeyOf] at hq hp ⊢
  icases hq.1 $$ Hsk with
    ⟨Hsks, Hskp, Hpub, Htree, Hleaf, Hcache, Honce, Hleaves, %Hnn⟩
  icases hp.1 $$ Hpub with ⟨Hpks, Hslr, Hsfr, %Hpn⟩
  wp_apply wpTreeStructurePtr K T _ (prescribedTree st) dq (prescribed_ne_join hv)
    $$ [Htree] as Htree
  · iframe
  wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 82) (by decide) as %s0 ⟨Hs, Hcap, -⟩
  wp_apply wpAppendNode s0 [] _ skSeed dq h0 $$ [Hs Hcap Hsks] as %s1 ⟨Hs, Hcap, Hsks⟩
  · iframe
  wp_apply wpAppendNode s1 _ _ skPrf dq h1 $$ [Hs Hcap Hskp] as %s2 ⟨Hs, Hcap, Hskp⟩
  · iframe
  wp_apply wpAppendNode s2 _ _ pkSeed dq h2 $$ [Hs Hcap Hpks] as %s3 ⟨Hs, Hcap, Hpks⟩
  · iframe
  wp_apply wpAppendNode s3 _ _ slRoot dq h3 $$ [Hs Hcap Hslr] as %s4 ⟨Hs, Hcap, Hslr⟩
  · iframe
  wp_apply wp_slice_literal (V := w8) [st.Shape', st.Depth']
  isplitr
  · ipureintro; rfl
  iintro %p ⟨Hp, Hpc⟩
  wp_auto
  wp_apply wp_slice_append (V := w8) s4 _ _ _ (DFrac.own 1) $$ [Hs Hcap Hp]
    as %s5 ⟨Hs, Hcap, -⟩
  · iframe
  rw [show ofU8 ([] ++ skSeed ++ skPrf ++ pkSeed ++ slRoot) ++ [st.Shape', st.Depth'] =
    ofU8 ([] ++ skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth']) by
      simp [ofU8, toU8]]
  wp_apply wpAppendNode s5 _ _ sfRoot dq h4 $$ [Hs Hcap Hsfr] as %s6 ⟨Hs, Hcap, Hsfr⟩
  · iframe
  wp_auto
  simp only [prescribed_ne_custom hv, decide_false]
  wp_auto
  iapply HΦ
  simp only [List.nil_append]
  iframe
  iapply hq.2
  iframe
  isplitl [Hpks Hslr Hsfr]
  · iapply hp.2
    iframe
    ipureintro; exact Hpn
  ipureintro; exact Hnn

/-- The Go public key `ParsePublicKey` builds from the bytes `bs`: its three
fields hold bytes 0 to 16, 16 to 32 and 32 to 48. -/
noncomputable def parsedPublicKey (bs : List UInt8) : PublicKey :=
  publicKeyOf (BtcLean.Shrincs.slice bs 0 16) (BtcLean.Shrincs.slice bs 16 32)
    (BtcLean.Shrincs.slice bs 32 48)

/-- **`ParsePublicKey` parses the spec's 48-byte public key.** For a slice
holding `bs`, with `ErrInvalidKeySize` holding `eKey`, `ParsePublicKey(b)`
gives the slice back and returns `(nil, eKey)` when `bs` is not 48 bytes long,
and otherwise a pointer to a fresh public key `parsedPublicKey bs`, whose
fields hold `bs`'s three 16-byte windows, with a nil error. -/
theorem wpParsePublicKey (K : ShrincsCode) (b : GoSlice) (bs : List UInt8) (dq : DFrac)
    (eKey : GoInterface) :
    {{ (b ↦*{dq} ofU8 bs ∗ globalAddr ErrInvalidKeySize ↦□ eKey : IProp GF) }}
      (App (Val (@! ParsePublicKey)) (Val #b))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); b ↦*{dq} ofU8 bs ∗
        if bs.length ≠ 48 then ⌜l = null ∧ e = eKey⌝ else
        ⌜e = interface.nil⌝ ∗ l ↦ parsedPublicKey bs }} := by
  have := K.ParsePublicKey_unfold; have := K.publicKey_type; have := K.node_type
  wp_start as ⟨Hb, #Hg⟩
  ihave %Hsl := ownSlice_len $$ Hb
  wp_auto
  have hlen : bs.length = (sint.Z b.len).toNat := by simpa [ofU8] using Hsl.1
  by_cases h48 : b.len = W64 48
  swap
  · simp only [h48, decide_false, Bool.not_false]
    wp_auto
    have hne : bs.length ≠ 48 := fun h => h48 (by
      have h1 : sint.Z b.len = 48 := by have := Hsl.2; omega
      simp only [sint.Z] at h1
      apply BitVec.eq_of_toInt_eq; rw [h1]; rfl)
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  have hbs : bs.length = 48 := by rw [hlen, h48]; rfl
  simp only [h48, _root_.decide_true, Bool.not_true, hbs]
  wp_auto
  ihave %Hw := ownSlice_wf $$ Hb
  have hcap : (48 : Int) ≤ sint.Z b.cap := by rw [h48] at Hw; exact Hw.2
  have hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 16) ∧
      sint.Z (W64 16) ≤ sint.Z b.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 16) = 16 from rfl]; omega⟩
  have hb2 : 0 ≤ sint.Z (W64 16) ∧ sint.Z (W64 16) ≤ sint.Z (W64 32) ∧
      sint.Z (W64 32) ≤ sint.Z b.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 32) = 32 from rfl]; omega⟩
  have hb3 : 0 ≤ sint.Z (W64 32) ∧ sint.Z (W64 32) ≤ sint.Z (W64 48) ∧
      sint.Z (W64 48) ≤ sint.Z b.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 48) = 48 from rfl]; omega⟩
  icases (publicKey_fields K _ _ _).1 $$ pk with ⟨Hpks, Hslr, Hsfr, %Hpn⟩
  have hz : (zeroValDef : PublicKey).pkSeed' = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzs : (zeroValDef : PublicKey).slRoot' = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzf : (zeroValDef : PublicKey).sfRoot' = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzl : ((List.replicate 16 (W8 0)) : List w8).length = 16 := by simp
  rw [hz, hzs, hzf]
  simp only [hb1, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl b bs dq (W64 0) (W64 16) 0 rfl rfl (by omega)
    $$ [Hpks Hb] as %r1 ⟨Hpks, Hb⟩
  · iframe
  simp only [hb2, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl b bs dq (W64 16) (W64 32) 16 rfl rfl (by omega)
    $$ [Hslr Hb] as %r2 ⟨Hslr, Hb⟩
  · iframe
  simp only [hb3, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl b bs dq (W64 32) (W64 48) 32 rfl rfl (by omega)
    $$ [Hsfr Hb] as %r3 ⟨Hsfr, Hb⟩
  · iframe
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hp := publicKey_fields (GF := GF) K pk_ptr (parsedPublicKey bs) (DFrac.own 1)
  simp only [parsedPublicKey, publicKeyOf] at hp ⊢
  ihave Hpk := hp.2 $$ [Hpks Hslr Hsfr]
  · iframe; ipureintro; exact Hpn
  iapply HΦ
  iframe
  ipureintro; rfl

/-- The structure `ParsePrivateKey` reads from the bytes `bs`: byte 64 is the
shape and byte 65 the depth. -/
noncomputable def parsedStructure (bs : List UInt8) : Structure :=
  Structure.mk (bs.getD 64 0).toBitVec (bs.getD 65 0).toBitVec

/-- The Go private key `ParsePrivateKey` builds from the bytes `bs`: `skSeed`,
`skPRF`, `pkSeed` and `slRoot` hold bytes 0 to 16, 16 to 32, 32 to 48 and 48
to 64, `sfRoot` holds bytes 66 to 82, and the structure is
`parsedStructure bs`. -/
noncomputable def parsedPrivateKey (bs : List UInt8) : PrivateKey :=
  privateKeyMk (BtcLean.Shrincs.slice bs 0 16) (BtcLean.Shrincs.slice bs 16 32)
    (BtcLean.Shrincs.slice bs 32 48) (BtcLean.Shrincs.slice bs 48 64)
    (BtcLean.Shrincs.slice bs 66 82) (parsedStructure bs) (zero_val sync.Once) slice.nil

/-- **`ParsePrivateKey` parses the spec's 82-byte secret key.** For a slice
holding `bs`, assume a non-custom shape byte whenever at least 82 bytes are
available. With `ErrInvalidKeySize` holding `eKey` and
`ErrInvalidStructure` holding a non-nil `eS`, `ParsePrivateKey(b)` gives the
slice back and returns `(nil, eKey)` when the length differs from 82.
Otherwise it returns `(nil, eS)` when the structure bytes 64 and 65 are not
shape 0, or shape 1 with depth at most 32, and a pointer to a fresh private
key `parsedPrivateKey bs` with a nil error when they are. -/
theorem wpParsePrivateKey [sync.Assumptions] (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (b : GoSlice) (bs : List UInt8) (dq : DFrac)
    (hnc : 82 ≤ bs.length → (parsedStructure bs).Shape' ≠ W8 255)
    (eKey eS : GoInterface) (heS : eS ≠ interface.nil) :
    {{ (b ↦*{dq} ofU8 bs ∗ globalAddr ErrInvalidKeySize ↦□ eKey ∗
        globalAddr ErrInvalidStructure ↦□ eS : IProp GF) }}
      (App (Val (@! ParsePrivateKey)) (Val #b))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); b ↦*{dq} ofU8 bs ∗
        if bs.length ≠ 82 then ⌜l = null ∧ e = eKey⌝ else
        if (parsedStructure bs).Shape' = W8 0 ∨
            ((parsedStructure bs).Shape' = W8 1 ∧ (parsedStructure bs).Depth'.toNat ≤ 32) then
          ⌜e = interface.nil⌝ ∗ l ↦ parsedPrivateKey bs
        else ⌜l = null ∧ e = eS⌝ }} := by
  have := K.ParsePrivateKey_unfold; have := K.privateKey_type; have := K.publicKey_type
  have := K.structure_type; have := K.shape_type; have := K.node_type
  have := K.leafSecret_type; have := T.tree_type; have := T.treeKind_type; have := C.cache_type
  wp_start as ⟨Hb, #Hg1, #Hg2⟩
  ihave %Hsl := ownSlice_len $$ Hb
  wp_auto
  have hlen : bs.length = (sint.Z b.len).toNat := by simpa [ofU8] using Hsl.1
  by_cases hshort : sint.Z b.len < sint.Z (W64 82)
  · simp only [hshort, _root_.decide_true]
    wp_auto
    have hne : bs.length ≠ 82 := by rw [show sint.Z (W64 82) = 82 from rfl] at hshort; omega
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  simp only [hshort, decide_false]
  wp_auto
  rw [show sint.Z (W64 82) = 82 from rfl] at hshort
  have hi64 : 0 ≤ sint.Z (W64 64) ∧ sint.Z (W64 64) < sint.Z b.len := by
    rw [show sint.Z (W64 64) = 64 from rfl]; omega
  have hi65 : 0 ≤ sint.Z (W64 65) ∧ sint.Z (W64 65) < sint.Z b.len := by
    rw [show sint.Z (W64 65) = 65 from rfl]; omega
  simp only [hi64, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index b (sint.Z (W64 64)) _ dq (bs.getD 64 0).toBitVec hi64.1 $$ [Hb]
    with Hb
  · iframe; ipureintro
    rw [show (sint.Z (W64 64)).toNat = 64 from rfl]
    simp [ofU8, List.getD_eq_getElem?_getD, show 64 < bs.length by omega]
  simp only [hi65, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index b (sint.Z (W64 65)) _ dq (bs.getD 65 0).toBitVec hi65.1 $$ [Hb]
    with Hb
  · iframe; ipureintro
    rw [show (sint.Z (W64 65)).toNat = 65 from rfl]
    simp [ofU8, List.getD_eq_getElem?_getD, show 65 < bs.length by omega]
  have hnc' := hnc (by omega)
  simp only [parsedStructure] at hnc'
  simp only [hnc', decide_false]
  wp_auto
  by_cases h82 : b.len = W64 82
  swap
  · simp only [h82, decide_false, Bool.not_false]
    wp_auto
    have hne : bs.length ≠ 82 := fun h => h82 (by
      have h1 : sint.Z b.len = 82 := by have := Hsl.2; omega
      simp only [sint.Z] at h1
      apply BitVec.eq_of_toInt_eq; rw [h1]; rfl)
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  have hbs : bs.length = 82 := by rw [hlen, h82]; rfl
  simp only [h82, _root_.decide_true, Bool.not_true, hbs]
  wp_auto
  wp_apply wpStructureTreePtr K T s_ptr (parsedStructure bs) (DFrac.own 1) eS $$ [s] as s
  · isplitl [s]
    · simp only [parsedStructure]; iexact s
    · iexact Hg2
  by_cases hv : (parsedStructure bs).Shape' = W8 0 ∨
      ((parsedStructure bs).Shape' = W8 1 ∧ (parsedStructure bs).Depth'.toNat ≤ 32)
  swap
  · obtain ⟨i, rfl⟩ : ∃ i, eS = GoInterface.ok i := by
      cases eS with
      | nil => exact absurd rfl heS
      | ok i => exact ⟨i, rfl⟩
    simp only [validStructure, hv, ↓reduceIte]
    wp_auto
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  simp only [validStructure, hv, ↓reduceIte]
  wp_auto
  ihave %Hw := ownSlice_wf $$ Hb
  have hcap : (82 : Int) ≤ sint.Z b.cap := by rw [h82] at Hw; exact Hw.2
  have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 16) ∧
      sint.Z (W64 16) ≤ sint.Z b.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 16) = 16 from rfl]; omega⟩
  have hb16 : 0 ≤ sint.Z (W64 16) ∧ sint.Z (W64 16) ≤ sint.Z (W64 32) ∧
      sint.Z (W64 32) ≤ sint.Z b.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 32) = 32 from rfl]; omega⟩
  have hb32 : 0 ≤ sint.Z (W64 32) ∧ sint.Z (W64 32) ≤ sint.Z (W64 48) ∧
      sint.Z (W64 48) ≤ sint.Z b.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 48) = 48 from rfl]; omega⟩
  have hb48 : 0 ≤ sint.Z (W64 48) ∧ sint.Z (W64 48) ≤ sint.Z (W64 64) ∧
      sint.Z (W64 64) ≤ sint.Z b.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 64) = 64 from rfl]; omega⟩
  have hb66 : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ sint.Z (W64 82) ∧
      sint.Z (W64 82) ≤ sint.Z b.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 82) = 82 from rfl]; omega⟩
  icases (privateKey_fields K T C _ _ _).1 $$ sk with
    ⟨Hsks, Hskp, Hpub, Htree, Hleaf, Hcache, Honce, Hleaves, %Hnn⟩
  icases (publicKey_fields K _ _ _).1 $$ Hpub with ⟨Hpks, Hslr, Hsfr, %Hpn⟩
  have hz : (zeroValDef : node) = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzp : (zeroValDef : PublicKey).pkSeed' = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzl : ((List.replicate 16 (W8 0)) : List w8).length = 16 := by simp
  rw [hz, hzp]
  simp only [hb0, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl b bs dq (W64 0) (W64 16) 0 rfl rfl (by omega)
    $$ [Hsks Hb] as %r1 ⟨Hsks, Hb⟩
  · iframe
  simp only [hb16, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl b bs dq (W64 16) (W64 32) 16 rfl rfl (by omega)
    $$ [Hskp Hb] as %r2 ⟨Hskp, Hb⟩
  · iframe
  simp only [hb32, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl b bs dq (W64 32) (W64 48) 32 rfl rfl (by omega)
    $$ [Hpks Hb] as %r3 ⟨Hpks, Hb⟩
  · iframe
  simp only [hb48, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl b bs dq (W64 48) (W64 64) 48 rfl rfl (by omega)
    $$ [Hslr Hb] as %r4 ⟨Hslr, Hb⟩
  · iframe
  simp only [hb66, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl b bs dq (W64 66) (W64 82) 66 rfl rfl (by omega)
    $$ [Hsfr Hb] as %r5 ⟨Hsfr, Hb⟩
  · iframe
  wp_apply wpNewLeafSecret K T C _ _ _ (parsedStructure bs) _ hv
    $$ [Hsks Htree] as ⟨Hsks, Htree⟩
  · iframe
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.reduceAdd]
  have hp := publicKey_fields (GF := GF) K (structFieldRef PrivateKey go!"pub" sk_ptr)
    (parsedPrivateKey bs).pub' (DFrac.own 1)
  simp only [parsedPrivateKey, privateKeyMk, publicKeyOf] at hp ⊢
  ihave Hpub := hp.2 $$ [Hpks Hslr Hsfr]
  · iframe; ipureintro; exact Hpn
  have hq := privateKey_fields (GF := GF) K T C sk_ptr (parsedPrivateKey bs) (DFrac.own 1)
  simp only [parsedPrivateKey, privateKeyMk, publicKeyOf] at hq
  ihave Hsk := hq.2 $$ [Hsks Hskp Hpub Htree Hleaf Hcache Honce Hleaves]
  · iframe; ipureintro; exact Hnn
  iapply HΦ
  iframe
  ipureintro; rfl

end
/-- Two adjacent slices `[a, b)` and `[b, c)` of a byte string join to the
slice `[a, c)`. -/
theorem slice_append_slice (x : List UInt8) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    BtcLean.Shrincs.slice x a b ++ BtcLean.Shrincs.slice x b c =
      BtcLean.Shrincs.slice x a c := by
  simp only [BtcLean.Shrincs.slice]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

/-- The two bytes at `k` and `k + 1` of a byte string, read as Go bytes and
converted back, are its slice `[k, k + 2)`. -/
theorem slice_two (x : List UInt8) (k : Nat) (h : k + 2 ≤ x.length) :
    BtcLean.Shrincs.slice x k (k + 2) =
      toU8 [(x.getD k 0).toBitVec, (x.getD (k + 1) 0).toBitVec] := by
  apply List.ext_getElem
  · simp [BtcLean.Shrincs.slice_length h, toU8]
  · intro i h1 h2
    have hi : i < 2 := by simpa [toU8] using h2
    interval_cases i <;> simp [BtcLean.Shrincs.slice, toU8, List.getD_eq_getElem?_getD,
      List.getElem_drop, show k < x.length by omega, show k + 1 < x.length by omega]

/-- A 48-byte string is the join of its three 16-byte windows. -/
theorem split48 (bs : List UInt8) (h : bs.length = 48) :
    BtcLean.Shrincs.slice bs 0 16 ++ BtcLean.Shrincs.slice bs 16 32 ++
      BtcLean.Shrincs.slice bs 32 48 = bs := by
  rw [slice_append_slice _ (by norm_num) (by norm_num),
    slice_append_slice _ (by norm_num) (by norm_num), ← h, BtcLean.Shrincs.slice_zero_length]

/-- Each 16-byte window of a byte string of at least `k + 16` bytes has 16
bytes. -/
theorem slice16_length (bs : List UInt8) (k : Nat) (h : k + 16 ≤ bs.length) :
    (BtcLean.Shrincs.slice bs k (k + 16)).length = 16 := by
  rw [BtcLean.Shrincs.slice_length h]; omega

section pure
variable [GooseExts]

/-- An 82-byte string is the join of its windows `[0, 16)`, `[16, 32)`,
`[32, 48)`, `[48, 64)`, the structure bytes of `parsedStructure` and the
window `[66, 82)`, which is the layout of the spec's secret key. -/
theorem split82 (bs : List UInt8) (h : bs.length = 82) :
    BtcLean.Shrincs.slice bs 0 16 ++ BtcLean.Shrincs.slice bs 16 32 ++
      BtcLean.Shrincs.slice bs 32 48 ++ BtcLean.Shrincs.slice bs 48 64 ++
      toU8 [(parsedStructure bs).Shape', (parsedStructure bs).Depth'] ++
      BtcLean.Shrincs.slice bs 66 82 = bs := by
  rw [show toU8 [(parsedStructure bs).Shape', (parsedStructure bs).Depth'] =
      BtcLean.Shrincs.slice bs 64 (64 + 2) from (slice_two bs 64 (by omega)).symm]
  simp only [Nat.reduceAdd]
  rw [slice_append_slice _ (by norm_num) (by norm_num),
    slice_append_slice _ (by norm_num) (by norm_num),
    slice_append_slice _ (by norm_num) (by norm_num),
    slice_append_slice _ (by norm_num) (by norm_num),
    slice_append_slice _ (by norm_num) (by norm_num), ← h, BtcLean.Shrincs.slice_zero_length]

/-- **Parsing a serialized public key gives the key back.** For 16-byte
`pkSeed`, `slRoot` and `sfRoot`, the public key `ParsePublicKey` builds from
`pkSeed ‖ slRoot ‖ sfRoot`, the bytes `Serialize` returns, is the key whose
fields hold them. -/
theorem parsedPublicKey_append (pkSeed slRoot sfRoot : List UInt8) (h0 : pkSeed.length = 16)
    (h1 : slRoot.length = 16) (h2 : sfRoot.length = 16) :
    parsedPublicKey (pkSeed ++ slRoot ++ sfRoot) = publicKeyOf pkSeed slRoot sfRoot := by
  simp only [parsedPublicKey]
  rw [BtcLean.Shrincs.slice_eq_of_eq_append (a := []) (m := pkSeed) (b := slRoot ++ sfRoot)
      (i := 0) (j := 16) (by simp) rfl (by omega),
    BtcLean.Shrincs.slice_eq_of_eq_append (a := pkSeed) (m := slRoot) (b := sfRoot)
      (i := 16) (j := 32) rfl h0 (by omega),
    BtcLean.Shrincs.slice_eq_of_eq_append (a := pkSeed ++ slRoot) (m := sfRoot) (b := [])
      (i := 32) (j := 48) (by simp) (by simp [h0, h1]) (by omega)]

/-- **Serializing a parsed public key gives the bytes back.** For a 48-byte
string `bs`, the three fields of `parsedPublicKey bs` joined in order are
`bs`. -/
theorem parsedPublicKey_bytes (bs : List UInt8) (h : bs.length = 48) :
    parsedPublicKey bs = publicKeyOf (BtcLean.Shrincs.slice bs 0 16)
      (BtcLean.Shrincs.slice bs 16 32) (BtcLean.Shrincs.slice bs 32 48) ∧
    BtcLean.Shrincs.slice bs 0 16 ++ BtcLean.Shrincs.slice bs 16 32 ++
      BtcLean.Shrincs.slice bs 32 48 = bs :=
  ⟨rfl, split48 bs h⟩

/-- **Parsing a serialized private key gives the key back.** For 16-byte
`skSeed`, `skPRF`, `pkSeed`, `slRoot`, `sfRoot` and any structure `st`, the
private key `ParsePrivateKey` builds from `skSeed ‖ skPRF ‖ pkSeed ‖ slRoot ‖
shape ‖ depth ‖ sfRoot`, the bytes `Serialize` returns, is the key whose fields
hold them. -/
theorem parsedPrivateKey_append (skSeed skPrf pkSeed slRoot sfRoot : List UInt8)
    (st : Structure) (h0 : skSeed.length = 16) (h1 : skPrf.length = 16)
    (h2 : pkSeed.length = 16) (h3 : slRoot.length = 16) (h4 : sfRoot.length = 16) :
    parsedPrivateKey (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++
      sfRoot) =
        privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st (zero_val sync.Once) slice.nil := by
  set S := toU8 [st.Shape', st.Depth'] with hS
  have hSl : S.length = 2 := rfl
  set sk := skSeed ++ skPrf ++ pkSeed ++ slRoot ++ S ++ sfRoot with hsk
  have hl : sk.length = 82 := by simp [hsk, h0, h1, h2, h3, h4, hSl]
  have s0 : BtcLean.Shrincs.slice sk 0 16 = skSeed :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := []) (b := skPrf ++ pkSeed ++ slRoot ++ S ++ sfRoot)
      (by simp [hsk]) rfl (by simp [h0])
  have s1 : BtcLean.Shrincs.slice sk 16 32 = skPrf :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed) (b := pkSeed ++ slRoot ++ S ++ sfRoot)
      (by simp [hsk]) h0 (by simp [h1])
  have s2 : BtcLean.Shrincs.slice sk 32 48 = pkSeed :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed ++ skPrf) (b := slRoot ++ S ++ sfRoot)
      (by simp [hsk]) (by simp [h0, h1]) (by simp [h2])
  have s3 : BtcLean.Shrincs.slice sk 48 64 = slRoot :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed ++ skPrf ++ pkSeed) (b := S ++ sfRoot)
      (by simp [hsk]) (by simp [h0, h1, h2]) (by simp [h3])
  have s4 : BtcLean.Shrincs.slice sk 64 66 = S :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed ++ skPrf ++ pkSeed ++ slRoot)
      (b := sfRoot) (by simp [hsk]) (by simp [h0, h1, h2, h3]) (by simp [hSl])
  have s5 : BtcLean.Shrincs.slice sk 66 82 = sfRoot :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed ++ skPrf ++ pkSeed ++ slRoot ++ S)
      (b := []) (by simp [hsk]) (by simp [h0, h1, h2, h3, hSl]) (by simp [h4])
  have hst : parsedStructure sk = st := by
    have e := slice_two sk 64 (by omega)
    rw [s4, hS] at e
    simp only [toU8, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    obtain ⟨e1, e2⟩ := e
    cases st
    simp only [parsedStructure, Structure.mk.injEq]
    constructor
    · have := congrArg UInt8.toBitVec e1; simpa using this.symm
    · have := congrArg UInt8.toBitVec e2; simpa using this.symm
  simp only [parsedPrivateKey, s0, s1, s2, s3, s5, hst]

/-- **A successfully parsed private key meets `Sign`'s precondition.** For an
82-byte string `bs`, the five key fields of `parsedPrivateKey bs` are 16 bytes
long, and the key is `privateKeyMk` of those fields and `parsedStructure bs`,
so `wpSign` applies to it whenever `ParsePrivateKey` accepts `bs` (the
structure is then valid). The secret key that `wpSign` passes to the spec is
`bs` itself. -/
theorem parsedPrivateKey_wellFormed (bs : List UInt8) (h : bs.length = 82) :
    (BtcLean.Shrincs.slice bs 0 16).length = 16 ∧ (BtcLean.Shrincs.slice bs 16 32).length = 16 ∧
    (BtcLean.Shrincs.slice bs 32 48).length = 16 ∧ (BtcLean.Shrincs.slice bs 48 64).length = 16 ∧
    (BtcLean.Shrincs.slice bs 66 82).length = 16 ∧
    parsedPrivateKey bs = privateKeyMk (BtcLean.Shrincs.slice bs 0 16)
      (BtcLean.Shrincs.slice bs 16 32) (BtcLean.Shrincs.slice bs 32 48)
      (BtcLean.Shrincs.slice bs 48 64) (BtcLean.Shrincs.slice bs 66 82) (parsedStructure bs)
      (zero_val sync.Once) slice.nil ∧
    BtcLean.Shrincs.slice bs 0 16 ++ BtcLean.Shrincs.slice bs 16 32 ++
      BtcLean.Shrincs.slice bs 32 48 ++ BtcLean.Shrincs.slice bs 48 64 ++
      toU8 [(parsedStructure bs).Shape', (parsedStructure bs).Depth'] ++
      BtcLean.Shrincs.slice bs 66 82 = bs :=
  ⟨slice16_length bs 0 (by omega), slice16_length bs 16 (by omega),
    slice16_length bs 32 (by omega), slice16_length bs 48 (by omega),
    slice16_length bs 66 (by omega), rfl, split82 bs h⟩

/-- The public key a private key from `GenerateKey` holds is the parsed form
of the spec's public key. -/
theorem privateKeyOf_pub (seckey pubkey : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) :
    (privateKeyOf seckey pubkey st once leaves).pub' = parsedPublicKey pubkey := rfl

end pure

section roundTrip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`ParsePublicKey(pk.Serialize())` returns an equal key.** For a public
key whose fields hold the 16-byte `pkSeed`, `slRoot` and `sfRoot`,
`ParsePublicKey(pk.Serialize())` returns a pointer to a fresh public key
holding the same three fields and a nil error, and gives `pk`'s points-to
back. -/
theorem wpParsePublicKey_serialize (K : ShrincsCode) (pk : Loc)
    (pkSeed slRoot sfRoot : List UInt8) (dq : DFrac) (h0 : pkSeed.length = 16)
    (h1 : slRoot.length = 16) (h2 : sfRoot.length = 16) (eKey : GoInterface) :
    {{ (pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot ∗
        globalAddr ErrInvalidKeySize ↦□ eKey : IProp GF) }}
      (App (Val (@! ParsePublicKey))
        (App (Val (pk @!! go.GoType.PointerType PublicKey.ty @!! go!"Serialize")) (Val #())))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); ⌜e = interface.nil⌝ ∗
        l ↦ publicKeyOf pkSeed slRoot sfRoot ∗ pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot }} := by
  iintro %Φ ⟨Hpk, #Hg⟩ HΦ
  wp_apply wpPublicKeySerialize K pk pkSeed slRoot sfRoot dq h0 h1 h2 $$ [Hpk]
    as %s ⟨Hs, -, Hpk⟩
  · iframe
  wp_apply wpParsePublicKey K s (pkSeed ++ slRoot ++ sfRoot) (DFrac.own 1) eKey $$ [Hs Hg]
    as %l %e ⟨-, Hr⟩
  · iframe; iexact Hg
  have hl : (pkSeed ++ slRoot ++ sfRoot).length = 48 := by simp [h0, h1, h2]
  simp only [hl, not_true_eq_false, ↓reduceIte,
    parsedPublicKey_append pkSeed slRoot sfRoot h0 h1 h2]
  icases Hr with ⟨%He, Hl⟩
  iapply HΦ
  iframe
  ipureintro; exact He

/-- **`ParsePrivateKey(sk.Serialize())` preserves the signing fields.** For a
private key whose fields hold the 16-byte `skSeed`, `skPRF`, `pkSeed`,
`slRoot`, `sfRoot` and a valid structure `st` (shape 0, or shape 1 with depth
at most 32), with the two error globals holding `eKey` and a non-nil `eS`,
`ParsePrivateKey(sk.Serialize())` returns a pointer to a fresh private key
holding the same signing fields and structure with empty caches. The call
returns a nil error and restores ownership of `sk`. -/
theorem wpParsePrivateKey_serialize [sync.Assumptions] (K : ShrincsCode) (T : TreeCode)
    (C : KeyCode) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) (dq : DFrac)
    (h0 : skSeed.length = 16) (h1 : skPrf.length = 16) (h2 : pkSeed.length = 16)
    (h3 : slRoot.length = 16) (h4 : sfRoot.length = 16)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32))
    (eKey eS : GoInterface) (heS : eS ≠ interface.nil) :
    {{ (sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves ∗
        globalAddr ErrInvalidKeySize ↦□ eKey ∗ globalAddr ErrInvalidStructure ↦□ eS :
        IProp GF) }}
      (App (Val (@! ParsePrivateKey))
        (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Serialize")) (Val #())))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); ⌜e = interface.nil⌝ ∗
        l ↦ privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st (zero_val sync.Once) slice.nil ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves }} := by
  iintro %Φ ⟨Hsk, #Hg1, #Hg2⟩ HΦ
  wp_apply wpPrivateKeySerialize K T C sk skSeed skPrf pkSeed slRoot sfRoot st once leaves dq
    hv h0 h1 h2 h3 h4
    $$ [Hsk] as %s ⟨Hs, -, Hsk⟩
  · iframe
  set bs := skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot
    with hbs
  have hl : bs.length = 82 := by simp [hbs, h0, h1, h2, h3, h4, toU8]
  have hp := parsedPrivateKey_append skSeed skPrf pkSeed slRoot sfRoot st h0 h1 h2 h3 h4
  rw [← hbs] at hp
  have hst : parsedStructure bs = st := by
    exact congrArg (fun v : PrivateKey => v.leaf'.structure') hp
  have hnc : (parsedStructure bs).Shape' ≠ W8 255 := by
    rw [hst]; exact prescribed_ne_custom hv
  wp_apply wpParsePrivateKey K T C s bs (DFrac.own 1) (fun _ => hnc) eKey eS heS $$ [Hs]
    as %l %e ⟨-, Hr⟩
  · iframe
    isplitl
    · iexact Hg1
    · iexact Hg2
  have hv' : (bs.getD 64 0).toBitVec = W8 0 ∨
      ((bs.getD 64 0).toBitVec = W8 1 ∧ (bs.getD 65 0).toBitVec.toNat ≤ 32) := by
    rw [← hst] at hv; simpa only [parsedStructure] using hv
  simp only [hl, not_true_eq_false, ↓reduceIte, hv', hp]
  icases Hr with ⟨%He, Hl⟩
  iapply HΦ
  iframe
  ipureintro; exact He

/-- **A key from `GenerateKey` serializes to the spec's secret key.** For a
48-byte seed and a structure for which the spec's `shrincsKeygen` returns
`(seckey, pubkey)`, `sk.Serialize()` on the private key
`privateKeyOf seckey pubkey st once leaves` returns a fresh slice holding `seckey`. -/
theorem wpPrivateKeySerialize_of (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (sk : Loc) (sd : List UInt8)
    (hsd : sd.length = 48) (st : Structure) (seckey pubkey : List UInt8)
    (hk : BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) = .ok (seckey, pubkey))
    (once : sync.Once) (leaves : GoSlice) (dq : DFrac) :
    {{ (sk ↦{dq} privateKeyOf seckey pubkey st once leaves : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Serialize")) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* ofU8 seckey ∗ ownSliceCap w8 s (DFrac.own 1) ∗
        sk ↦{dq} privateKeyOf seckey pubkey st once leaves }} := by
  obtain ⟨hv, -, skSeed, skPrf, pkSeed, slRoot, sfRoot, h0, h1, h2, h3, h4, hsec, -, -, -, hpk⟩ :=
    shrincsKeygen_ok sd hsd st hk
  rw [hpk once leaves, hsec]
  exact wpPrivateKeySerialize K T C sk skSeed skPrf pkSeed slRoot sfRoot st once leaves dq
    hv h0 h1 h2 h3 h4

/-- **A 48-byte public key serializes to its bytes.** For a 48-byte string
`bs`, `pk.Serialize()` on the public key `parsedPublicKey bs`, whose fields
hold `bs`'s three 16-byte windows, returns a fresh slice holding `bs`. The
public key of `privateKeyOf seckey pubkey st once leaves` is `parsedPublicKey pubkey`, so
for a key from `GenerateKey` this is the spec's public key. -/
theorem wpPublicKeySerialize_bytes (K : ShrincsCode) (pk : Loc) (bs : List UInt8)
    (h : bs.length = 48) (dq : DFrac) :
    {{ (pk ↦{dq} parsedPublicKey bs : IProp GF) }}
      (App (Val (pk @!! go.GoType.PointerType PublicKey.ty @!! go!"Serialize")) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* ofU8 bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗
        pk ↦{dq} parsedPublicKey bs }} := by
  have hs := wpPublicKeySerialize (GF := GF) K pk (BtcLean.Shrincs.slice bs 0 16)
    (BtcLean.Shrincs.slice bs 16 32) (BtcLean.Shrincs.slice bs 32 48) dq
    (slice16_length bs 0 (by omega)) (slice16_length bs 16 (by omega))
    (slice16_length bs 32 (by omega))
  rw [split48 bs h] at hs
  exact hs

end roundTrip

end ShrincsGo
end Perennial
