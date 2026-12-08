import Shrincs.MessageHash
import Txscript.Crypto.Hash.HmacGooseProof
import Txscript.Crypto.Hash.Fips140

/-!
  # Go's HMAC-SHA-256 computes `BtcLean.HmacSha256.hmacSha256`

  Goose's translation of the standard library's HMAC
  (`Txscript/Crypto/Hash/HmacGoose.lean`, `generate_hmac.py`) on the path
  `hmac.New(sha256.New, key)`, `Write` and `Sum(nil)` takes.

  `hmacState hp key msg` is the state of an `*HMAC` keyed with `key` that has
  absorbed `msg`: its pads hold the zero-padded key XORed with `0x36` and
  `0x5c`, and its inner SHA-256 digest has absorbed the inner pad and `msg`.
  The triples cover keys of 14 to 64 bytes, the range SHRINCS uses (16 and
  64 bytes): a shorter key makes `Sum` call `fips140.RecordNonApproved`, which
  has no translation, and a longer key is hashed first, which the spec's
  `hmacSha256` does not do. `crypto/hmac.New` checks
  `fips140only.Enforced()`, so its triple takes `GodebugFips140NotOnly`.

  Checked claims:
  - `xorPrefix_step`, `xorPrefix_getElem`: the list facts of `New`'s two
    XOR loops.
  - `zipWith_replicate_right`, `toU8_hmacPad`, `hmacSha256_eq`: the pads Go
    builds are the spec's, and the outer hash of the outer pad and the inner
    hash is `hmacSha256`.
  - `digest_loc_ne`: two owned SHA-256 digests are at different addresses,
    so `New`'s check that the constructor returned two distinct values passes.
  - `wpUnwrap`, `wpUnwrapNew`: `fips140hash.UnwrapNew(sha256.New)` returns a
    constructor of fresh SHA-256 digests.
  - `wpFipsNew`, `wpHmacNew`: `hmac.New(sha256.New, key)` returns an
    `*HMAC` in `hmacState hp key []` and gives the key back.
  - `hmacWriteSpec`: `Write` appends to the message (`writeSpec`).
  - `wpHmacSum`: `Sum(nil)` returns a fresh slice holding
    `hmacSha256 key msg` and leaves the state unchanged.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256

namespace ShrincsGo

/-- **The code assumptions of the HMAC proofs**: the HMAC functions and methods
on the path `hmac.New(sha256.New, key)`, `Write` and `Sum` takes are Goose's
translations of their Go bodies, and the `HMAC` and `marshalable` types satisfy
their snapshot `TypeAssumptions`. -/
structure HmacCode [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- The `HMAC` type's facts and method bodies. -/
  hmac_type : crypto.internal.fips140.hmac.HMAC.TypeAssumptions
  /-- The `marshalable` interface type's facts. -/
  marshalable_type : crypto.internal.fips140.hmac.marshalable.TypeAssumptions
  /-- `crypto/hmac.New` unfolds to its body. -/
  hmacNew_unfold : FuncUnfold crypto.hmac.New [] crypto.hmac.New.impl
  /-- The generic `crypto/internal/fips140/hmac.New`, at `hash.Hash`, unfolds to its body. -/
  fipsNew_unfold : FuncUnfold crypto.internal.fips140.hmac.New [hash.Hash.ty]
    (crypto.internal.fips140.hmac.New.impl hash.Hash.ty)
  /-- `crypto/internal/fips140hash.Unwrap` unfolds to its body. -/
  unwrap_unfold : FuncUnfold crypto.internal.fips140hash.Unwrap []
    crypto.internal.fips140hash.Unwrap.impl
  /-- The generic `crypto/internal/fips140hash.UnwrapNew`, at `hash.Hash`, unfolds to its
  body. -/
  unwrapNew_unfold : FuncUnfold crypto.internal.fips140hash.UnwrapNew [hash.Hash.ty]
    (crypto.internal.fips140hash.UnwrapNew.impl hash.Hash.ty)
  /-- Perennial's `crypto/internal/fips140only` and `crypto/fips140` code runs. -/
  fips140only : crypto.internal.fips140only.Assumptions

/-- One step of XORing a list in place: XORing element `k` of a list whose first `k`
elements are XORed extends the XORed prefix by one. -/
theorem xorPrefix_step (pk : List w8) (c : w8) (k : Nat) (hk : k < pk.length) :
    ((pk.take k).map (· ^^^ c) ++ pk.drop k).set k (pk[k] ^^^ c) =
      (pk.take (k + 1)).map (· ^^^ c) ++ pk.drop (k + 1) := by
  have hl : ((pk.take k).map (· ^^^ c)).length = k := by simp; omega
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.drop_eq_getElem_cons hk,
    List.set_cons_zero]
  rw [List.map_take, List.map_take, List.take_add_one, List.getElem?_map,
    List.getElem?_eq_getElem hk]
  simp

/-- Element `k` of a list whose first `k` elements are XORed is the list's own element `k`. -/
theorem xorPrefix_getElem (pk : List w8) (c : w8) (k : Nat) (hk : k < pk.length) :
    ((pk.take k).map (· ^^^ c) ++ pk.drop k)[k]? = some pk[k] := by
  have hl : ((pk.take k).map (· ^^^ c)).length = k := by simp; omega
  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self, List.getElem?_drop]
  simp [hk]

/-- The 64-byte block HMAC XORs with a pad byte `c`: the key padded with zero bytes to 64 bytes,
each byte XORed with `c`. -/
noncomputable def hmacPad (key : List w8) (c : w8) : List w8 :=
  (key ++ List.replicate (64 - key.length) (W8 0)).map (· ^^^ c)

/-- Zipping a list with a constant list of the same length is mapping with the constant as the
second operand. -/
theorem zipWith_replicate_right {α β γ : Type} (f : α → β → γ) (b : β) (l : List α) :
    List.zipWith f l (List.replicate l.length b) = l.map (f · b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

/-- The pad of a key of at most 64 bytes, as Lean bytes, is the spec's XOR of the zero-padded
key with the 64 copies of the pad byte. -/
theorem toU8_hmacPad (key : List w8) (c : w8) (hk : key.length ≤ 64) :
    toU8 (hmacPad key c) =
      List.zipWith (· ^^^ ·) (toU8 key ++ List.replicate (64 - (toU8 key).length) 0)
        (List.replicate 64 (UInt8.ofBitVec c)) := by
  have hl : (toU8 key ++ List.replicate (64 - (toU8 key).length) 0).length = 64 := by
    simp; omega
  have hz := zipWith_replicate_right (fun x y : UInt8 => x ^^^ y) (UInt8.ofBitVec c)
    (toU8 key ++ List.replicate (64 - (toU8 key).length) 0)
  rw [hl] at hz
  rw [hz]
  simp only [hmacPad, toU8, List.map_map, List.map_append, List.map_replicate, List.length_map]
  rfl

/-- **HMAC as Go's code computes it is `hmacSha256`**: the outer hash of the outer pad followed
by the inner hash of the inner pad followed by the message, for a key of at most 64 bytes. -/
theorem hmacSha256_eq (key msg : List w8) (hk : key.length ≤ 64) :
    BtcLean.Sha256.sha256 (toU8 (hmacPad key (W8 92) ++
        ofU8 (BtcLean.Sha256.sha256 (toU8 (hmacPad key (W8 54) ++ msg))))) =
      BtcLean.HmacSha256.hmacSha256 (toU8 key) (toU8 msg) := by
  simp only [TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_ofU8, toU8_hmacPad key _ hk]
  rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `fips140hash.Unwrap(h)` for a `hash.Hash` holding a `*sha256.Digest` returns `h`:
the type assertion to `*sha3.SHA3` fails. -/
theorem wpUnwrap (H : HmacCode) (KS : Sha256Code) (p : Loc) :
    {{ (True : IProp GF) }}
      (App (Val (@! crypto.internal.fips140hash.Unwrap))
        (Val #(interface.mkOk (go.GoType.PointerType Digest.ty) #p)))
    {{ RET #(interface.mkOk (go.GoType.PointerType Digest.ty) #p); True }} := by
  have := H.unwrap_unfold; have := KS.hash_type
  wp_start
  wp_auto
  wp_end

/-- `f` is a hash constructor returning fresh SHA-256 digests: each call `f()` returns a
`hash.Hash` holding a new `*sha256.Digest` that has absorbed nothing. -/
noncomputable abbrev freshDigestFn (f : GoFunc) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF,
    (∀ p : Loc, (∃ v : Digest, p ↦ v ∗ ⌜absorbed v []⌝) -∗
      Φ #(interface.mkOk (go.GoType.PointerType Digest.ty) #p)) -∗
    WP (App (Val #f) (Val #())) {{ Φ }})

instance freshDigestFn_persistent (f : GoFunc) : Persistent (freshDigestFn (GF := GF) f) := by
  unfold freshDigestFn; infer_instance

/-- Two fully owned SHA-256 digests are at different locations: their `is224` fields cannot
share a heap cell. Both points-tos are given back. -/
theorem digest_loc_ne (KS : Sha256Code) (p q : Loc) (v w : Digest) :
    (p ↦ v ∗ q ↦ w : IProp GF) ⊢ ⌜p ≠ q⌝ ∗ p ↦ v ∗ q ↦ w := by
  have := KS.digest_type
  by_cases h : p = q
  · subst h
    iintro ⟨Hp, Hq⟩
    ihave Hp := typedPointsto_split _ _ _ $$ Hp
    ihave Hq := typedPointsto_split _ _ _ $$ Hq
    dsimp only [typedPointstoDef]
    icases Hp with ⟨-, -, -, -, Hp, -⟩
    icases Hq with ⟨-, -, -, -, Hq, -⟩
    ihave Hp := typedPointsto_split _ _ _ $$ Hp
    ihave Hq := typedPointsto_split _ _ _ $$ Hq
    rw [typedPointstoDef_heap Bool go.intoVal_inj, typedPointstoDef_heap Bool go.intoVal_inj]
    icombine Hp Hq gives %Hv
    exact absurd (DFrac.valid_op_own Hv.1) (by simp)
  · iintro ⟨Hp, Hq⟩
    iframe
    ipureintro; exact h

/-- `fips140hash.UnwrapNew(sha256.New)` at `hash.Hash` returns a constructor of fresh SHA-256
digests. -/
theorem wpUnwrapNew (H : HmacCode) (KS : Sha256Code) (E : GenericSha256Executed) :
    {{ (True : IProp GF) }}
      (App (Val #(functions crypto.internal.fips140hash.UnwrapNew [hash.Hash.ty]))
        (Val #(functions crypto.sha256.New [])))
    {{ (f : GoFunc), RET #f; freshDigestFn f }} := by
  have := H.unwrapNew_unfold; have := KS.hash_type
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist newHash
  imodintro
  iapply HΦ
  unfold freshDigestFn
  imodintro
  iintro %Φ' HΦ'
  wp_auto
  wp_apply (wpHashNew KS E) as %p ⟨%v, Hp, %Hv⟩
  wp_apply (wpUnwrap H KS p)
  iapply HΦ'
  iexists v
  iframe
  ipureintro; exact Hv

/-- **The state of an HMAC-SHA-256 `*HMAC` at `hp` keyed with `key` that has absorbed `msg`**:
the pads hold the 64-byte key block XORed with `0x36` and `0x5c`, the key is between 14 and 64
bytes long, `marshaled` and `forHKDF` are false, the inner digest has absorbed the inner pad
followed by `msg`, and the outer digest holds some state that `Sum` resets. -/
noncomputable def hmacState (hp : Loc) (key msg : List w8) : IProp GF :=
  iprop(∃ (po pi : Loc) (isl osl : GoSlice) (kl : w64) (ob : List w8),
    hp ↦ crypto.internal.fips140.hmac.HMAC.mk osl isl
      (interface.mkOk (go.GoType.PointerType Digest.ty) #po)
      (interface.mkOk (go.GoType.PointerType Digest.ty) #pi) false false kl ∗
    ⌜key.length = sint.nat kl ∧ 0 ≤ sint.Z kl⌝ ∗ ⌜14 ≤ key.length ∧ key.length ≤ 64⌝ ∗
    isl ↦* hmacPad key (W8 54) ∗ ownSliceCap w8 isl (DFrac.own 1) ∗
    osl ↦* hmacPad key (W8 92) ∗ ownSliceCap w8 osl (DFrac.own 1) ∗
    sha256Digest (interface.mk (go.GoType.PointerType Digest.ty) #po) ob ∗
    sha256Digest (interface.mk (go.GoType.PointerType Digest.ty) #pi) (hmacPad key (W8 54) ++ msg))

-- The linter reports `irename` as doing nothing, since it changes only a name in the Iris
-- context; the loop invariants below refer to the renamed hypotheses.
set_option linter.unusedTactic false in
/-- With `_K` initialised, the generic `fips140/hmac.New(f, key)` at `hash.Hash`, for a
constructor `f` of fresh SHA-256 digests and a key of 14 to 64 bytes, returns an `*HMAC` keyed
with `key` that has absorbed nothing, and gives the key back. -/
theorem wpFipsNew (H : HmacCode) (KS : Sha256Code) (E : GenericSha256Executed) (f : GoFunc)
    (ks : GoSlice) (key : List w8) (dk : DFrac) (hk : 14 ≤ key.length ∧ key.length ≤ 64) :
    {{ (sha256Pkg ∗ freshDigestFn f ∗ ks ↦*{dk} key : IProp GF) }}
      (App (App (Val #(functions crypto.internal.fips140.hmac.New [hash.Hash.ty])) (Val #f))
        (Val #ks))
    {{ (hp : Loc), RET #hp; ks ↦*{dk} key ∗ hmacState hp key [] }} := by
  have := H.fipsNew_unfold; have := H.hmac_type
  have := KS.hash_type; have := KS.digest_type
  wp_start as ⟨#Hf, Hk⟩
  wp_auto
  wp_bind (App (Val #f) (Val #()))
  iapply Hf
  iintro %po ⟨%vo, Hpo, %Hvo⟩
  wp_auto
  wp_bind (App (Val #f) (Val #()))
  iapply Hf
  iintro %pi ⟨%vi, Hpi, %Hvi⟩
  wp_auto
  icases digest_loc_ne KS po pi vo vi $$ [Hpo Hpi] with ⟨%Hne, Hpo, Hpi⟩
  · iframe
  wp_bind (App (Val wrapDeferRecover) _)
  iapply wp_with_defer_recover
  iintro %dfr %pnc Hdfr Hpnc
  wp_auto
  rw [decide_eq_false Hne]
  wp_auto
  wp_apply (wp_recoverPanic pnc _) $$ [Hpnc] as Hpnc
  · iexact Hpnc
  wp_method_call
  wp_call
  wp_auto
  ihave %Hklen := ownSlice_len $$ Hk
  wp_apply (wp_slice_make2 (V := w8) (st := go.byte.SliceType) (t := go.byte) (W64 64))
    as %isl ⟨His, Hisc⟩
  · ipureintro; decide
  wp_apply (wp_slice_make2 (V := w8) (st := go.byte.SliceType) (t := go.byte) (W64 64))
    as %osl ⟨Hos, Hosc⟩
  · ipureintro; decide
  dsimp only
  have hgt : ¬ sint.Z (W64 64) < sint.Z ks.len := by
    have : sint.nat ks.len ≤ 64 := Hklen.1 ▸ hk.2
    word
  rw [decide_eq_false hgt]
  wp_auto
  wp_apply (wp_slice_copy isl _ ks key dk) $$ [His Hk] as %n1 ⟨%Hn1, His, Hk⟩
  · iframe
  wp_auto
  wp_apply (wp_slice_copy osl _ ks key dk) $$ [Hos Hk] as %n2 ⟨%Hn2, Hos, Hk⟩
  · iframe
  have hpad : List.take (List.replicate 64 (zero_val w8)).length key ++
      List.drop key.length (List.replicate 64 (zero_val w8)) =
      key ++ List.replicate (64 - key.length) (W8 0) := by
    rw [List.length_replicate, List.take_of_length_le (by omega), List.drop_replicate]; rfl
  rw [hpad]
  set pk := key ++ List.replicate (64 - key.length) (W8 0) with hpk
  have hpklen : pk.length = 64 := by simp [hpk]; omega
  ihave %Hislen := ownSlice_len $$ His
  rename_i ikey_ptr
  irename : (ikey_ptr ↦ zero_val w64 : IProp GF) => ikey
  ihave IH : iprop(∃ (k kk : w64),
      "i" ∷ i_ptr ↦ k ∗ "ikey" ∷ ikey_ptr ↦ kk ∗
      "His" ∷ isl ↦* ((pk.take (sint.Z k).toNat).map (· ^^^ W8 54) ++ pk.drop (sint.Z k).toNat) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 64⌝) $$ [i ikey His]
  · iexists _, _
    iframe
    simp only [show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, List.take_zero, List.map_nil,
      List.drop_zero, List.nil_append]
    iframe
    ipureintro; decide
  wp_for IH
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z isl.len := ⟨Hk.1, Hif⟩
    have hkl : (sint.Z k).toNat < pk.length := by
      have : pk.length = (sint.Z isl.len).toNat := Hislen.1
      omega
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index isl (sint.Z k) _ _ pk[(sint.Z k).toNat] Hk.1 $$ [His] with His
    · iframe; ipureintro; exact xorPrefix_getElem pk _ _ hkl
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_auto
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index isl (sint.Z k) _ _ pk[(sint.Z k).toNat] Hk.1 $$ [His] with His
    · iframe; ipureintro; exact xorPrefix_getElem pk _ _ hkl
    wp_apply wp_store_slice_index isl (sint.Z k) _ (pk[(sint.Z k).toNat] ^^^ W8 54) $$ [His]
      with His
    · iframe; ipureintro; simp; omega
    rw [xorPrefix_step pk _ _ hkl]
    wp_for_post
    iframe
    iexists (k + W64 1), _
    iframe
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    rw [hk1, show (sint.Z k + 1).toNat = (sint.Z k).toNat + 1 by omega]
    iframe
    ipureintro; omega
  have hk64 : (sint.Z k).toNat = pk.length := by
    have : pk.length = (sint.Z isl.len).toNat := Hislen.1
    omega
  rw [hk64, List.take_of_length_le (le_refl _), List.drop_of_length_le (le_refl _),
    List.append_nil]
  ihave %Hoslen := ownSlice_len $$ Hos
  rename_i okey_ptr
  irename : (okey_ptr ↦ zero_val w64 : IProp GF) => okey
  ihave IH : iprop(∃ (k kk : w64),
      "i" ∷ i_ptr ↦ k ∗ "okey" ∷ okey_ptr ↦ kk ∗
      "Hos" ∷ osl ↦* ((pk.take (sint.Z k).toNat).map (· ^^^ W8 92) ++ pk.drop (sint.Z k).toNat) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 64⌝) $$ [i okey Hos]
  · iexists _, _
    iframe
    simp only [show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, List.take_zero, List.map_nil,
      List.drop_zero, List.nil_append]
    iframe
    ipureintro; decide
  wp_for IH
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z osl.len := ⟨Hk.1, Hif⟩
    have hkl : (sint.Z k).toNat < pk.length := by
      have : pk.length = (sint.Z osl.len).toNat := Hoslen.1
      omega
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index osl (sint.Z k) _ _ pk[(sint.Z k).toNat] Hk.1 $$ [Hos] with Hos
    · iframe; ipureintro; exact xorPrefix_getElem pk _ _ hkl
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_auto
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index osl (sint.Z k) _ _ pk[(sint.Z k).toNat] Hk.1 $$ [Hos] with Hos
    · iframe; ipureintro; exact xorPrefix_getElem pk _ _ hkl
    wp_apply wp_store_slice_index osl (sint.Z k) _ (pk[(sint.Z k).toNat] ^^^ W8 92) $$ [Hos]
      with Hos
    · iframe; ipureintro; simp; omega
    rw [xorPrefix_step pk _ _ hkl]
    wp_for_post
    iframe
    iexists (k + W64 1), _
    iframe
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    rw [hk1, show (sint.Z k + 1).toNat = (sint.Z k).toNat + 1 by omega]
    iframe
    ipureintro; omega
  have hk64 : (sint.Z k).toNat = pk.length := by
    have : pk.length = (sint.Z osl.len).toNat := Hoslen.1
    omega
  rw [hk64, List.take_of_length_le (le_refl _), List.drop_of_length_le (le_refl _),
    List.append_nil]
  ihave #Hwi := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #pi) $$ Hpkg
  ihave Hdi : sha256Digest (GF := GF) (interface.mk (go.GoType.PointerType Digest.ty) #pi) []
    $$ [Hpi]
  · iexists pi, vi
    iframe
    ipureintro; exact ⟨rfl, Hvi⟩
  ihave Hdo : sha256Digest (GF := GF) (interface.mk (go.GoType.PointerType Digest.ty) #po) []
    $$ [Hpo]
  · iexists po, vo
    iframe
    ipureintro; exact ⟨rfl, Hvo⟩
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF)
      (interface.mk (go.GoType.PointerType Digest.ty) #pi) (sha256Digest _) [] isl _ _)
    $$ [Hdi His] as ⟨Hdi, His⟩
  · iframe; iframe Hwi
  wp_auto
  iapply HΦ
  iframe
  unfold hmacState
  iexists po, pi, isl, osl, ks.len, []
  have hin : hmacPad key (W8 54) ++ [] = [] ++ List.map (fun x => x ^^^ W8 54) pk := by
    simp [hmacPad, hpk]
  rw [hin]
  iframe
  ipureintro
  exact ⟨Hklen, hk⟩

/-- With `_K` initialised and `crypto/fips140`'s package state, when the `fips140` setting is
not `only`, `crypto/hmac.New(sha256.New, key)` for a key of 14 to 64 bytes returns, as a
`hash.Hash`, an `*HMAC` keyed with `key` that has absorbed nothing, and gives the key back. -/
theorem wpHmacNew (H : HmacCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (ks : GoSlice) (key : List w8) (dk : DFrac) (hk : 14 ≤ key.length ∧ key.length ≤ 64) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ ks ↦*{dk} key : IProp GF) }}
      (App (App (Val (@! crypto.hmac.New)) (Val #(functions crypto.sha256.New []))) (Val #ks))
    {{ (hp : Loc), RET #(interface.mkOk
          (go.GoType.PointerType crypto.internal.fips140.hmac.HMAC.ty) #hp);
        ks ↦*{dk} key ∗ hmacState hp key [] }} := by
  have := H.hmacNew_unfold; have := H.fips140only; have := H.hmac_type; have := KS.hash_type
  wp_start as Hk
  wp_auto
  wp_apply (wpUnwrapNew H KS E) as %f #Hf
  ihave #HE := pkgFact_access _ _ _ $$ Hpkg2
  wp_apply (TxscriptHash.wpFips140OnlyEnforced_false hoff) $$ [HE]
  · iexact HE
  wp_apply (wpFipsNew H KS E f ks key dk hk) $$ [Hk] as %hp ⟨Hk, Hs⟩
  · iframe; iexact Hf
  iapply HΦ
  iframe

/-- With `_K` initialised, an HMAC-SHA-256 `*HMAC` is a writer whose state is
`hmacState hp key` (`TxscriptSighash.writeSpec`): `Write` appends to the message the inner digest
has absorbed. -/
theorem hmacWriteSpec (H : HmacCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hp : Loc) (key : List w8) :
    sha256Pkg ⊢ TxscriptSighash.writeSpec GF
      (interface.mk (go.GoType.PointerType crypto.internal.fips140.hmac.HMAC.ty) #hp)
      (hmacState hp key) := by
  have := H.hmac_type; have := KS.hash_type; have := KS.digest_type
  unfold TxscriptSighash.writeSpec
  iintro #Hpkg
  imodintro
  iintro %bs %d %sl %dq %Φ Hs Hsl HΦ
  unfold hmacState
  icases Hs with ⟨%po, %pi, %isl, %osl, %kl, %ob, Hhp, %Hkl, %Hk, His, Hisc, Hos, Hosc, Hdo, Hdi⟩
  ihave #Hwi := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #pi) $$ Hpkg
  wp_method_call
  wp_call
  wp_auto
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF)
      (interface.mk (go.GoType.PointerType Digest.ty) #pi) (sha256Digest _) _ sl dq d)
    $$ [Hdi Hsl] as ⟨Hdi, Hsl⟩
  · iframe; iframe Hwi
  wp_auto
  iapply HΦ $$ [-Hsl] Hsl
  iexists po, pi, isl, osl, kl, ob
  rw [List.append_assoc]
  iframe
  ipureintro; exact ⟨Hkl, Hk⟩


/-- With `_K` initialised, `h.Sum(nil)` of an HMAC-SHA-256 `*HMAC` keyed with `key` that has
absorbed `msg` returns a fresh slice holding `hmacSha256 key msg`, and leaves the HMAC keyed with
`key` and holding `msg`. -/
theorem wpHmacSum (H : HmacCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (hp : Loc) (key msg : List w8) :
    {{ (sha256Pkg ∗ hmacState hp key msg : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType crypto.internal.fips140.hmac.HMAC.ty) go!"Sum"
        #hp)) (Val #slice.nil))
    {{ (s : GoSlice), RET #s;
        s ↦* ofU8 (BtcLean.HmacSha256.hmacSha256 (toU8 key) (toU8 msg)) ∗
        hmacState hp key msg }} := by
  have := H.hmac_type; have := KS.hash_type; have := KS.digest_type
  wp_start as Hs
  unfold hmacState
  icases Hs with ⟨%po, %pi, %isl, %osl, %kl, %ob, Hhp, %Hkl, %Hk, His, Hisc, Hos, Hosc, Hdo, Hdi⟩
  wp_auto
  have hkl : ¬ sint.Z kl < sint.Z (W64 14) := by
    have : sint.Z (W64 14) = 14 := rfl
    have := Hkl.1
    have : (sint.Z kl).toNat = sint.nat kl := rfl
    omega
  rw [decide_eq_false hkl]
  wp_auto
  wp_bind (App (Val #(methods (go.GoType.PointerType Digest.ty) go!"Sum" #pi)) (Val #slice.nil))
  iapply wpDigestSum KS E hR (interface.mk (go.GoType.PointerType Digest.ty) #pi) _ slice.nil
  iframe Hdi Hpkg
  iintro Hdi %hs Hhs
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply wp_slice_append (V := w8) (t := go.byte) slice.nil [] hs _ (DFrac.own 1)
    $$ [Hnil Hcap Hhs] as %rs ⟨Hrs, Hrsc, -⟩
  · iframe Hhs
    isplitl []
    · iexact Hnil
    · iexact Hcap
  iexists rs
  isplitr
  · ipureintro; rfl
  wp_auto
  wp_apply (wpDigestReset KS (interface.mk (go.GoType.PointerType Digest.ty) #po) ob) $$ [Hdo]
    as Hdo
  · iexact Hdo
  ihave #Hwo := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #po) $$ Hpkg
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF)
      (interface.mk (go.GoType.PointerType Digest.ty) #po) (sha256Digest _) [] osl _ _)
    $$ [Hdo Hos] as ⟨Hdo, Hos⟩
  · iframe; iframe Hwo
  ihave %Hrsl := ownSlice_wf _ _ _ $$ Hrs
  have hb : 0 ≤ sint.Z (0 : w64) ∧ sint.Z (0 : w64) ≤ sint.Z rs.len := ⟨le_refl _, Hrsl.1⟩
  simp only [hb, Hrsl.2, _root_.and_self, ↓reduceIte]
  rw [show (0 : w64) = W64 0 from rfl]
  wp_auto
  ihave Hrs := (ownSlice_trivial_slice rs _ _).1 $$ Hrs
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF)
      (interface.mk (go.GoType.PointerType Digest.ty) #po) (sha256Digest _) _
      (slice.slice rs w8 (W64 0) rs.len) _ _)
    $$ [Hdo Hrs] as ⟨Hdo, Hrs⟩
  · iframe; iframe Hwo
  ihave Hrs := ownSlice_trivial_slice_2 rs _ _ $$ Hrs
  wp_auto
  have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
      sint.Z (W64 0) ≤ sint.Z rs.cap := ⟨le_refl _, le_refl _, le_trans Hrsl.1 Hrsl.2⟩
  simp only [hb0]
  icases ownSlice_slice_with_cap (W64 0) (W64 0) rs _
      ⟨le_refl _, le_refl _, Hrsl.1⟩ $$ [Hrs Hrsc] with ⟨-, Hmid, Hcap0⟩
  · iframe
  have hsub : ∀ vs : List w8, subslice (sint.nat (W64 0)) (sint.nat (W64 0)) vs = [] := by
    intro vs; simp [subslice]
  rw [hsub]
  wp_auto
  wp_bind (App (Val #(methods (go.GoType.PointerType Digest.ty) go!"Sum" #po))
    (Val #(slice.slice rs w8 (W64 0) (W64 0))))
  iapply wpDigestSum KS E hR (interface.mk (go.GoType.PointerType Digest.ty) #po) _
    (slice.slice rs w8 (W64 0) (W64 0))
  iframe Hdo Hpkg
  iintro Hdo %hs2 Hhs2
  wp_apply wp_slice_append (V := w8) (t := go.byte) (slice.slice rs w8 (W64 0) (W64 0)) []
      hs2 _ (DFrac.own 1) $$ [Hmid Hcap0 Hhs2] as %r ⟨Hr, -, -⟩
  · iframe
  iexists r
  isplitr
  · ipureintro; rfl
  wp_auto
  iapply HΦ
  simp only [List.nil_append]
  rw [hmacSha256_eq key msg Hk.2]
  iframe Hr
  iexists po, pi, isl, osl, kl, _
  iframe
  ipureintro; exact ⟨Hkl, Hk⟩


end
end ShrincsGo
end Perennial
