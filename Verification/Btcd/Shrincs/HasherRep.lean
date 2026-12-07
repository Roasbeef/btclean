import Shrincs.Hasher

/-!
  # A hasher keyed to `pk_seed`, with its scratch buffers hidden

  `hasherRep marshaled t pkSeed` says that `t` is a `*hasher` whose `h` is a
  SHA-256 digest and whose `midstate` holds the marshaled state of a digest
  that has absorbed `pk_seed ‖ 0^48`. It hides the scratch fields `buf` and
  `sum` and the digest's current state, which every hash call overwrites, so
  callers such as the chain loops carry one assertion that each call gives
  back unchanged. `HasherHyps` bundles the hypotheses every hash triple takes:
  the code assumptions, the Script proofs' SHA-256 hypotheses and
  `UnmarshalContract`.

  Checked claims:
  - `wpTweakRep`, `wpFRep`, `wpH2Rep`, `wpPrfRep`: `tweak`, `f`, `h2` and
    `prf` on a `hasherRep` return the spec's tweaked hash, `hashF`, `hashH`
    and `prf`, and give the `hasherRep` back.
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
assumptions, the Script proofs' SHA-256 hypotheses, and `UnmarshalContract`
for the relation `marshaled`. -/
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

/-- **`t` is a hasher keyed to `pkSeed`**: `t.h` is a SHA-256 digest in some
state and `t.midstate` holds the marshaled state of a digest that has
absorbed `pkSeed ‖ 0^48`. -/
noncomputable abbrev hasherRep (marshaled : List w8 → List w8 → Prop) (t : Loc)
    (pkSeed : List UInt8) : IProp GF :=
  iprop(∃ (v : hasher) (ii : GoInterfaceOk) (bs ms : List w8) (dq : DFrac),
    t ↦ v ∗ ⌜v.h' = interface.ok ii⌝ ∗ sha256Digest ii bs ∗ v.midstate' ↦*{dq} ms ∗
    ⌜marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) ms⌝)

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
  icases Hr with ⟨%v, %ii, %bs, %ms, %dq, Ht, %hii, Hdig, Hms, %hms⟩
  wp_apply wpTweak H.code H.sha H.generic H.record marshaled H.unmarshal t v ii bs _ ms dq
      adrs (ofU8 adr.toBytes) da msl (ofU8 mb) dm hii hms
      (by simp [BtcLean.Shrincs.Address.toBytes_length]) (by simp; omega)
      $$ [Ht Hdig Hms Ha Hm] as ⟨⟨%v', Ht, %hv'⟩, Hdig, Hms, Ha, Hm⟩
  · iframe
  rw [tweak_bytes]
  iapply HΦ
  iframe
  rw [← hv'.2]
  iexists v', ii, _, ms, dq
  iframe
  ipureintro; exact ⟨hv'.1.trans hii, hms⟩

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
  icases Hr with ⟨%v, %ii, %bs, %ms, %dq, Ht, %hii, Hdig, Hms, %hms⟩
  wp_apply wpF H.code H.sha H.generic H.record marshaled H.unmarshal t v ii bs ms dq pkSeed
      adrs adr da m m1 dm hii hms hm1
      $$ [Ht Hdig Hms Ha Hm] as ⟨⟨%v', Ht, %hv'⟩, Hdig, Hms, Ha, Hm⟩
  · iframe
  iapply HΦ
  iframe
  rw [← hv'.2]
  iexists v', ii, _, ms, dq
  iframe
  ipureintro; exact ⟨hv'.1.trans hii, hms⟩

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
  icases Hr with ⟨%v, %ii, %bs, %ms, %dq, Ht, %hii, Hdig, Hms, %hms⟩
  wp_apply wpPrf H.code H.sha H.generic H.record marshaled H.unmarshal t v ii bs ms dq pkSeed
      adrs adr da m m1 dm hii hms hm1
      $$ [Ht Hdig Hms Ha Hm] as ⟨⟨%v', Ht, %hv'⟩, Hdig, Hms, Ha, Hm⟩
  · iframe
  iapply HΦ
  iframe
  rw [← hv'.2]
  iexists v', ii, _, ms, dq
  iframe
  ipureintro; exact ⟨hv'.1.trans hii, hms⟩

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
  icases Hr with ⟨%v, %ii, %bs, %ms, %dq, Ht, %hii, Hdig, Hms, %hms⟩
  wp_apply wpH2 H.code H.sha H.generic H.record marshaled H.unmarshal t v ii bs ms dq pkSeed
      adrs adr da left right l1 r1 dl dr hii hms hl1 hr1
      $$ [Ht Hdig Hms Ha Hl Hrt] as ⟨⟨%v', Ht, %hv'⟩, Hdig, Hms, Ha, Hl, Hrt⟩
  · iframe
  iapply HΦ
  iframe
  rw [← hv'.2]
  iexists v', ii, _, ms, dq
  iframe
  ipureintro; exact ⟨hv'.1.trans hii, hms⟩

end
end ShrincsGo
end Perennial
