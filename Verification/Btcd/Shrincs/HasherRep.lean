import Shrincs.Hasher

/-!
  # A hasher keyed to `pk_seed`, with its scratch buffers hidden

  `hasherRep marshaled t pkSeed` says that `t` is a `*hasher` whose `w`,
  `restore` and `save` are one SHA-256 digest and whose `midstate` holds the
  marshaled state of a digest that has absorbed `pk_seed ‖ 0^48`. It hides the
  scratch fields `buf` and `state` and the digest's current state, which every
  hash call overwrites, so callers such as the chain loops carry one assertion
  that each call gives back unchanged. `HasherHyps` bundles the hypotheses
  every hash triple takes: the code assumptions, the Script proofs' SHA-256
  hypotheses, `UnmarshalContract` and `AppendContract`.

  Checked claims:
  - `wpTweakRep`, `wpFRep`, `wpH2Rep`, `wpPrfRep`: `tweak`, `f`, `h2` and
    `prf` on a `hasherRep` return the spec's tweaked hash, `hashF`, `hashH`
    and `prf`, and give the `hasherRep` back.
  - `wpFChainRep`: `fChain` on a `hasherRep` returns the spec's chain of
    `hashF` steps and gives the `hasherRep` back.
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

/-- **The hypotheses of the SHRINCS hash triples**: the SHRINCS code
assumptions, the Script proofs' SHA-256 hypotheses, `UnmarshalContract` for the
relation `marshaled`, and `AppendContract`. -/
structure HasherHyps (marshaled : List w8 → List w8 → Prop) : Prop where
  /-- The SHRINCS code assumptions. -/
  code : ShrincsCode
  /-- The SHA-256 code assumptions. -/
  sha : Sha256Code
  /-- The generic SHA-256 implementation is the one executed. -/
  generic : GenericSha256Executed
  /-- The FIPS service indicator's specification. -/
  record : RecordApprovedSpec (GF := GF) (hG := hG)
  /-- `UnmarshalBinary` restores a marshaled state. -/
  unmarshal : UnmarshalContract (GF := GF) marshaled
  /-- `AppendBinary` serializes the chaining words. -/
  append : AppendContract (GF := GF)

/-- **`t` is a hasher keyed to `pkSeed`**: `t.w`, `t.restore` and `t.save` are
one SHA-256 digest in some state, `t.midstate` holds the marshaled state of a
digest that has absorbed `pkSeed ‖ 0^48`, and `pkSeed` is 16 bytes. -/
noncomputable abbrev hasherRep (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) : IProp GF :=
  iprop(∃ (v : hasher) (ii : GoInterfaceOk) (bs : List w8),
    t ↦ v ∗ ⌜DigestFields v ii⌝ ∗ sha256Digest ii bs ∗
    ⌜marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) v.midstate'.arr⌝ ∗
    ⌜pkSeed.length = 16⌝)

/-- `tweak(adrs, m)` on a hasher keyed to `pkSeed`, for an address array
holding `adr.toBytes` and a slice holding at most 560 bytes `mb`, returns the
first 16 bytes of `SHA-256(pkSeed ‖ 0^48 ‖ adr.toBytes ‖ mb)` and gives the
hasher, the address and the slice back. -/
theorem wpTweakRep (marshaled : List w8 → List w8 → Prop) (H : HasherHyps (GF := GF) marshaled)
    (t : Loc) (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (msl : GoSlice) (mb : List UInt8) (dm : DFrac) (hmb : mb.length ≤ 560) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        msl ↦*{dm} ofU8 mb : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"tweak")) (Val #adrs))
        (Val #msl))
    {{ RET #(array.mk 16 (ofU8 ((BtcLean.Sha256.sha256
          (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ mb)).take 16)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗ msl ↦*{dm} ofU8 mb }} := by
  iintro %Φ ⟨#Hpkg, Hr, Ha, Hm⟩ HΦ
  icases Hr with ⟨%v, %ii, %bs, Ht, %hf, Hdig, %hms, %hpk⟩
  wp_apply wpTweak H.code H.sha H.generic marshaled H.unmarshal H.append t v ii bs _
      adrs (ofU8 adr.toBytes) da msl (ofU8 mb) dm hf hms (seedBlock_length pkSeed hpk)
      (by simp [BtcLean.Shrincs.Address.toBytes_length]) (by simp; omega)
      $$ [Ht Hdig Ha Hm] as ⟨⟨%bf, %st, Ht⟩, ⟨%bs', Hdig⟩, Ha, Hm⟩
  · iframe
  rw [tweak_bytes]
  iapply HΦ
  iframe
  iexists _, ii, bs'
  iframe
  ipureintro; exact ⟨hf, hms, hpk⟩

/-- `f(adrs, m)` on a hasher keyed to `pkSeed` returns `hashF pkSeed adr m1`
and gives the hasher, the address and the node back. -/
theorem wpFRep (marshaled : List w8 → List w8 → Prop) (H : HasherHyps (GF := GF) marshaled)
    (t : Loc) (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (m : Loc) (m1 : List UInt8) (dm : DFrac) (hm1 : m1.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"f")) (Val #adrs)) (Val #m))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hashF pkSeed adr m1)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) }} := by
  iintro %Φ ⟨#Hpkg, Hr, Ha, Hm⟩ HΦ
  icases Hr with ⟨%v, %ii, %bs, Ht, %hf, Hdig, %hms, %hpk⟩
  wp_apply wpF H.code H.sha H.generic marshaled H.unmarshal H.append t v ii bs pkSeed
      adrs adr da m m1 dm hf hms hpk hm1
      $$ [Ht Hdig Ha Hm] as ⟨⟨%bf, %st, Ht⟩, ⟨%bs', Hdig⟩, Ha, Hm⟩
  · iframe
  iapply HΦ
  iframe
  iexists _, ii, bs'
  iframe
  ipureintro; exact ⟨hf, hms, hpk⟩

/-- `prf(adrs, skSeed)` on a hasher keyed to `pkSeed` returns
`prf pkSeed m1 adr` for a node holding `m1`, and gives the hasher, the address
and the node back. -/
theorem wpPrfRep (marshaled : List w8 → List w8 → Prop) (H : HasherHyps (GF := GF) marshaled)
    (t : Loc) (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (m : Loc) (m1 : List UInt8) (dm : DFrac) (hm1 : m1.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"prf")) (Val #adrs)) (Val #m))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.prf pkSeed m1 adr)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) }} := by
  iintro %Φ ⟨#Hpkg, Hr, Ha, Hm⟩ HΦ
  icases Hr with ⟨%v, %ii, %bs, Ht, %hf, Hdig, %hms, %hpk⟩
  wp_apply wpPrf H.code H.sha H.generic marshaled H.unmarshal H.append t v ii bs pkSeed
      adrs adr da m m1 dm hf hms hpk hm1
      $$ [Ht Hdig Ha Hm] as ⟨⟨%bf, %st, Ht⟩, ⟨%bs', Hdig⟩, Ha, Hm⟩
  · iframe
  iapply HΦ
  iframe
  iexists _, ii, bs'
  iframe
  ipureintro; exact ⟨hf, hms, hpk⟩

/-- `h2(adrs, left, right)` on a hasher keyed to `pkSeed` returns
`hashH pkSeed adr (l1 ++ r1)` and gives the hasher, the address and the nodes
back. -/
theorem wpH2Rep (marshaled : List w8 → List w8 → Prop) (H : HasherHyps (GF := GF) marshaled)
    (t : Loc) (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (left right : Loc) (l1 r1 : List UInt8) (dl dr : DFrac)
    (hl1 : l1.length = 16) (hr1 : r1.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        left ↦{dl} (array.mk 16 (ofU8 l1) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"h2")) (Val #adrs))
        (Val #left)) (Val #right))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hashH pkSeed adr (l1 ++ r1))) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        left ↦{dl} (array.mk 16 (ofU8 l1) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) }} := by
  iintro %Φ ⟨#Hpkg, Hr, Ha, Hl, Hrt⟩ HΦ
  icases Hr with ⟨%v, %ii, %bs, Ht, %hf, Hdig, %hms, %hpk⟩
  wp_apply wpH2 H.code H.sha H.generic marshaled H.unmarshal H.append t v ii bs pkSeed
      adrs adr da left right l1 r1 dl dr hf hms hpk hl1 hr1
      $$ [Ht Hdig Ha Hl Hrt] as ⟨⟨%bf, %st, Ht⟩, ⟨%bs', Hdig⟩, Ha, Hl, Hrt⟩
  · iframe
  iapply HΦ
  iframe
  iexists _, ii, bs'
  iframe
  ipureintro; exact ⟨hf, hms, hpk⟩

/-- `fChain(adrs, x, start, stop)` on a hasher keyed to `pkSeed`, for a 22-byte
address array `a` whose step-`j` address `adrOf j` is `a` with its last word
set to `j` and a 16-byte node `x`, returns `stop - start` steps of
`hashF pkSeed (adrOf j)` from `x` starting at step `start`, and gives the
hasher and the address back. -/
theorem wpFChainRep (marshaled : List w8 → List w8 → Prop) (H : HasherHyps (GF := GF) marshaled)
    (t : Loc) (pkSeed : List UInt8) (adrs : Loc) (a : List UInt8) (da : DFrac)
    (adrOf : Nat → BtcLean.Shrincs.Address)
    (hadr : ∀ j, j < 2 ^ 32 → (adrOf j).toBytes = a.take 18 ++ BtcLean.Shrincs.toBytesBE 4 j)
    (x : List UInt8) (start stop : w32) (ha : a.length = 22) (hx : x.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 a) : GoArray w8 22) : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fChain"))
        (Val #adrs)) (Val #(array.mk 16 (ofU8 x) : GoArray w8 16))) (Val #start)) (Val #stop))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.chainSteps
          (fun j n => BtcLean.Shrincs.hashF pkSeed (adrOf j) n) x start.toNat
          (stop.toNat - start.toNat))) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 a) : GoArray w8 22) }} := by
  iintro %Φ ⟨#Hpkg, Hr, Ha⟩ HΦ
  icases Hr with ⟨%v, %ii, %bs, Ht, %hf, Hdig, %hms, %hpk⟩
  wp_apply wpFChain H.code H.sha H.generic marshaled H.unmarshal H.append t v ii bs pkSeed
      adrs a da adrOf hadr x start stop hf hms hpk ha hx
      $$ [Ht Hdig Ha] as ⟨⟨%bf, %st, Ht⟩, ⟨%bs', Hdig⟩, Ha⟩
  · iframe
  iapply HΦ
  iframe
  iexists _, ii, bs'
  iframe
  ipureintro; exact ⟨hf, hms, hpk⟩

end
end ShrincsGo
end Perennial
