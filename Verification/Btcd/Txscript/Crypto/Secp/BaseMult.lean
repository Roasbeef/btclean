import Txscript.Crypto.Secp.Table
import Txscript.Crypto.Secp.ScalarInverse
import Txscript.Crypto.Secp.Schnorr
import Perennial.Proof.sync.Once__Do
import Perennial.Proof.sync.Once__doSlow
import Perennial.Proof.sync.Mutex__Lock
import Perennial.Proof.sync.Mutex__Unlock
import Perennial.Proof.sync.atomic.Link
import Perennial.Proof.internal.sync.Link

/-!
  # `ScalarBaseMultNonConst`, from the table and its body

  The normal build (no `tinygo` tag) compiles `curve_precompute.go`, whose
  `scalarBaseMultNonConst` calls `scalarBaseMultNonConstFast`: it gets the
  byte-point table from `s256BytePoints`, sets the result to `X = Y = Z = 0`,
  and adds entry `kb[i]` of window `i` for each of the 32 big-endian bytes of
  `k` with `AddNonConst(result, pt, result)`. The `tinygo` build's
  `scalarBaseMultNonConstSlow` is not proved here. This module proves the
  fast path from the table theorem `wpComputeBytePoints`.

  `s256BytePoints` runs `s256BytePointsOnce.Do(loadBytePoints)` and returns
  `s256BytePointsData`. Perennial proves `sync.Once.Do` given `isOnce o P Q`;
  here `P` (`BytePointsUnset`) is ownership of `s256BytePointsData`, and `Q`
  (`BytePointsReady`) says that it holds, read-only, a pointer to a table in
  `TableRep`. `isOnce` comes from `init_Once`, which consumes the zero-valued
  `Once` and `P` (`bytePointsOnce_init`). Package initialisation is not
  translated, so nothing here produces those two package variables; the
  theorems take `isOnce` as a precondition (persistent, so a caller can use it
  for every call), and `bytePointsOnce_init` states what a caller holding the
  two variables as package initialisation leaves them must give up for it.
  The value of `s256BytePointsData` before the first call does not matter:
  `loadBytePoints` overwrites it.

  `AddNonConst(result, pt, result)` aliases the result with the first
  argument. That call is assumed (`AddNonConstInPlaceContract`), with
  `AddNonConstContract` for the other calls the table needs; a zero byte
  reads entry 0, `X = Y = 0`, `Z = 1`, which `JacRep` admits as the point at
  infinity because Go's infinity test holds of it. `ModNScalar.Bytes` is
  proved from its body and `ScalarPutBytesUncheckedContract`.

  Checked claims:
  * `wpFieldZero`: `FieldVal.Zero` stores the zero value.
  * `wpScalarBytes`: `ModNScalar.Bytes` returns the 32-byte big-endian
    encoding of the scalar.
  * `bytePointsOnce_init`: the zero-valued `s256BytePointsOnce` and
    ownership of `s256BytePointsData` give `isOnce` for the two.
  * `wpLoadBytePoints`: `loadBytePoints` leaves `s256BytePointsData` holding
    a table in `TableRep`, read-only.
  * `wpS256BytePoints`: `s256BytePoints()` returns a pointer to a read-only
    table in `TableRep`.
  * `partialSum_succ`, `partialSum_full`: the sum of the table entries read
    for the first `i` bytes is `natOfBytes (take i) · 256^(32-i)`, and `k` at
    `i = 32`.
  * `wpScalarBaseMultNonConst`: `ScalarBaseMultNonConst(k, r)` stores a
    representation of `k⋅G` (the statement of `ScalarBaseMultContract`, with
    `isOnce` added to the precondition).
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open github_com.decred.dcrd.dcrec
open TxscriptCrypto

/-- The ten limb indices as Goose computes them. -/
theorem limbIdx10 :
    sint.Z (W64 0) = ((0 : Nat) : Int) ∧ sint.Z (W64 1) = ((0 + 1 : Nat) : Int) ∧
    sint.Z (W64 2) = ((0 + 1 + 1 : Nat) : Int) ∧ sint.Z (W64 3) = ((0 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 4) = ((0 + 1 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 5) = ((0 + 1 + 1 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 6) = ((0 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 7) = ((0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 8) = ((0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) : Int) ∧
    sint.Z (W64 9) = ((0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) : Int) := by
  decide

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- An array of ten words is the ten points-to of its elements, at the indices
Goose computes, at a non-null address. -/
theorem limbs10_split (p : Loc) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : w32) (dq : DFrac) :
    typedPointsto (GF := GF) p
        (array.mk 10 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : GoArray w32 10) dq ⊢
      iprop(typedPointsto (arrayIndexRef w32 (sint.Z (W64 0)) p) a0 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 1)) p) a1 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 2)) p) a2 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 3)) p) a3 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 4)) p) a4 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 5)) p) a5 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 6)) p) a6 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 7)) p) a7 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 8)) p) a8 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 9)) p) a9 dq ∗ ⌜p ≠ null⌝) := by
  iintro H
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ H
  ihave H := typedPointsto_split _ _ _ $$ H
  simp only [TypedPointsto.typedPointstoDef]
  icases H with ⟨%Hlen, H⟩
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := limbIdx10
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  icases H with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, -⟩
  iframe
  ipureintro
  exact Hnn

/-- The ten element points-to at a non-null address give back the array. -/
theorem limbs10_combine (p : Loc) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : w32) (dq : DFrac)
    (h : p ≠ null) :
    iprop(typedPointsto (GF := GF) (arrayIndexRef w32 (sint.Z (W64 0)) p) a0 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 1)) p) a1 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 2)) p) a2 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 3)) p) a3 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 4)) p) a4 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 5)) p) a5 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 6)) p) a6 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 7)) p) a7 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 8)) p) a8 dq ∗
        typedPointsto (arrayIndexRef w32 (sint.Z (W64 9)) p) a9 dq) ⊢
      typedPointsto p
        (array.mk 10 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : GoArray w32 10) dq := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := limbIdx10
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  isplit
  · ipureintro; rfl
  · isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    isplitl [H7]; · iexact H7
    isplitl [H8]; · iexact H8
    isplitl [H9]; · iexact H9
    iempintro

variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]

omit [secp256k1.v4.ModNScalar.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- `f.Zero()` stores zero in every limb, which is the zero value of
`FieldVal`. -/
theorem wpFieldZero (f : Loc) (v0 : secp256k1.v4.FieldVal) :
    {{ (f ↦ v0 : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.FieldVal.ty) go!"Zero" #f))
        (Val #()))
    {{ RET #(); f ↦ (zero_val secp256k1.v4.FieldVal) }} := by
  obtain ⟨⟨l⟩⟩ := v0
  wp_start as Hf
  ihave %Hfn := typedPointsto_not_null _ _ _ $$ Hf
  iStructNamedPrefix Hf "F"
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Fn
  ihave H := typedPointsto_split _ _ _ $$ Fn
  simp only [TypedPointsto.typedPointstoDef]
  icases H with ⟨%Hlen, H⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
    match l, Hlen with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  ihave Fn : structFieldRef secp256k1.v4.FieldVal go!"n" f ↦
      (array.mk 10 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : GoArray w32 10) $$ [H]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
    ipureintro
    rfl
  ihave ⟨F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, -⟩ :=
    limbs10_split _ _ _ _ _ _ _ _ _ _ _ _ $$ Fn
  wp_auto
  iapply HΦ
  ihave Fn := limbs10_combine _ _ _ _ _ _ _ _ _ _ _ _ Hnn $$
    [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
  · iframe
  iapply typedPointsto_combine _ _ _ Hfn
  simp only [TypedPointsto.typedPointstoDef]
  isplitl [Fn]
  · iExactEq Fn
    rfl
  · itrivial

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- The zero field value is normalized and denotes `0`. -/
theorem fvNorm_zero : FvNorm (zero_val secp256k1.v4.FieldVal) ∧
    fvNat (zero_val secp256k1.v4.FieldVal) = 0 := by
  have h : (zero_val secp256k1.v4.FieldVal).n'.arr = List.replicate 10 (W32 0) := rfl
  unfold FvNorm FvMag fvNat
  rw [h]
  refine ⟨⟨⟨by simp, by simp, by simp⟩, ?_⟩, by simp [limbsNat]⟩
  simp only [List.replicate, limbsNat]
  decide

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- A full 32-byte slice over `l` is the array at `l` (the converse of
`slice_array` at this length). -/
theorem array_of_slice32 (l : Loc) (vs : List w8) :
    (slice.mk l (W64 32) (W64 32) ↦* vs : IProp GF) ⊢
      typedPointsto (GF := GF) l (array.mk 32 vs : GoArray w8 32) (DFrac.own 1) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (⟨%h, -⟩ | ⟨H, -⟩)
  · exfalso
    have := congrArg (fun s : GoSlice => s.len) h
    simp only [slice.nil] at this
    exact absurd this (by decide)
  · iExactEq H
    rfl

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] in
/-- With `ScalarPutBytesUncheckedContract`, `s.Bytes()` returns the 32-byte
big-endian encoding of the scalar and leaves it unchanged. -/
theorem wpScalarBytes (hPB : ScalarPutBytesUncheckedContract GF) (s : Loc)
    (v : secp256k1.v4.ModNScalar) (dq : DFrac) (hv : MsValid v) :
    {{ (s ↦{dq} v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType secp256k1.v4.ModNScalar.ty) go!"Bytes" #s))
        (Val #()))
    {{ RET #(array.mk 32 (ofU8 (bytesOfNat 32 (msNat v))) : GoArray w8 32); s ↦{dq} v }} := by
  wp_start as Hs
  wp_auto
  rw [slice_arrayIndexRef_zero32]
  ihave Hb := slice_array (GF := GF) b_ptr 32 (zero_val (GoArray w8 32)) (by decide) $$ b
  wp_apply (hPB s _ v (zero_val (GoArray w8 32)).arr dq hv (by decide)) $$ [$Hs $Hb] as ⟨Hs, Hb⟩
  rw [show List.drop 32 (List.replicate 32 (zero_val w8)) = [] from by simp, List.append_nil]
  ihave Hb := array_of_slice32 _ _ $$ Hb
  wp_auto
  iapply HΦ
  iframe

end

/-! ### The `sync.Once` behind `s256BytePoints` -/

section once
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [sync.Assumptions]
variable [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
variable [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
variable [secp256k1.v4.bytePointTable.TypeAssumptions]

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.JacobianPoint.TypeAssumptions] [secp256k1.v4.PublicKey.TypeAssumptions]
  [secp256k1.v4.bytePointTable.TypeAssumptions] in
/-- Perennial's `sync.Once.Do` specification, linked from its proof and the
proofs of the `sync` and `internal/sync` functions it calls (the four lines of
Perennial's `Proof/sync/Link.lean` it needs). -/
theorem wpOnceDo : sync.Once.Do.spec (GF := GF) (hG := hG) :=
  sync.Once.Do.wp_proof sync.atomic.Bool.wp_Load
    (sync.Once.doSlow.wp_proof (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
      sync.atomic.Bool.wp_Load sync.atomic.Bool.wp_Store
      (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock))

variable (GF) in
/-- The precondition of the one run of `loadBytePoints`: ownership of the
package variable `s256BytePointsData`, at any value. -/
noncomputable def BytePointsUnset : IProp GF :=
  iprop(∃ v : Loc, globalAddr secp256k1.v4.s256BytePointsData ↦ v)

variable (GF) in
/-- What every call of `s256BytePointsOnce.Do(loadBytePoints)` returns:
`s256BytePointsData` holds, read-only, a pointer to a read-only table in
`TableRep`. -/
noncomputable def BytePointsReady : IProp GF :=
  iprop(∃ (t : Loc) (T : List (GoArray secp256k1.v4.JacobianPoint 256)),
    globalAddr secp256k1.v4.s256BytePointsData ↦□ t ∗
    t ↦□ (array.mk 32 T : secp256k1.v4.bytePointTable) ∗ ⌜TableRep T⌝)

/-- The table, once computed, is persistent. -/
instance instPersistentBytePointsReady : Persistent (BytePointsReady GF) := by
  unfold BytePointsReady; infer_instance

variable (GF) in
/-- The package state `s256BytePoints` needs: Perennial's `isPkgInit` of
`sync` (the precondition of its `Once.Do` specification), and the invariant of
`s256BytePointsOnce`: `loadBytePoints` runs once, from `BytePointsUnset`, and
every `Do` returns `BytePointsReady`. -/
noncomputable def BytePointsOnce : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync ∗
    sync.isOnce (globalAddr secp256k1.v4.s256BytePointsOnce) (BytePointsUnset GF)
      (BytePointsReady GF))

/-- `BytePointsOnce` is persistent. -/
instance instPersistentBytePointsOnce : Persistent (BytePointsOnce GF) := by
  unfold BytePointsOnce; infer_instance

omit [secp256k1.v4.FieldVal.TypeAssumptions] [secp256k1.v4.ModNScalar.TypeAssumptions]
  [secp256k1.v4.PublicKey.TypeAssumptions] [secp256k1.v4.JacobianPoint.TypeAssumptions]
  [secp256k1.v4.bytePointTable.TypeAssumptions] in
/-- With `sync` initialised, the zero-valued `s256BytePointsOnce` and ownership
of `s256BytePointsData`, as Go's package initialisation leaves them, give
`BytePointsOnce`. -/
theorem bytePointsOnce_init (E : CoPset) :
    (isPkgInit (PROP := IProp GF) pkg_id.sync ∗
      globalAddr secp256k1.v4.s256BytePointsOnce ↦ (zero_val sync.Once) ∗
      BytePointsUnset GF : IProp GF) ⊢ |={E}=> BytePointsOnce GF := by
  iintro ⟨#Hpkg, Ho, HP⟩
  imod sync.init_Once (globalAddr secp256k1.v4.s256BytePointsOnce) (BytePointsUnset GF)
    (BytePointsReady GF) E $$ [Ho HP] with #HO
  · iframe
  imodintro
  unfold BytePointsOnce
  iframe #

omit [sync.Assumptions] in
/-- With the field and group contracts, `loadBytePoints()` from
`BytePointsUnset` leaves `s256BytePointsData` holding, read-only, a pointer to
a read-only table in `TableRep` (`BytePointsReady`). -/
theorem wpLoadBytePoints (A : SecpArith GF) (B : SecpSchnorrArith GF) (G : SecpGroup GF)
    [FuncUnfold secp256k1.v4.loadBytePoints [] secp256k1.v4.loadBytePoints.impl]
    [FuncUnfold secp256k1.v4.computeBytePoints [] secp256k1.v4.computeBytePoints.impl]
    [FuncUnfold secp256k1.v4.computeWindow [] secp256k1.v4.computeWindow.impl]
    [FuncUnfold secp256k1.v4.windowToAffine [] secp256k1.v4.windowToAffine.impl]
    [FuncUnfold secp256k1.v4.makeJacobianG [] secp256k1.v4.makeJacobianG.impl] :
    {{ BytePointsUnset GF }}
      (App (Val #(functions secp256k1.v4.loadBytePoints [])) (Val #()))
    {{ RET #(); BytePointsReady GF }} := by
  wp_start as HP
  unfold BytePointsUnset
  icases HP with ⟨%v, Hd⟩
  iapply wp_fupd
  wp_auto
  wp_apply (wpComputeBytePoints A B G _) $$ [$«$r0»] as ⟨%T, Ht, %HT⟩
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ Hd with Hd
  imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ Ht with Ht
  imodintro
  iapply HΦ
  unfold BytePointsReady
  iexists _, T
  iframe
  ipureintro
  exact HT

/-- With the field and group contracts and `BytePointsOnce`, `s256BytePoints()`
returns a pointer to a read-only table in `TableRep`. -/
theorem wpS256BytePoints (A : SecpArith GF) (B : SecpSchnorrArith GF) (G : SecpGroup GF)
    [FuncUnfold secp256k1.v4.s256BytePoints [] secp256k1.v4.s256BytePoints.impl]
    [FuncUnfold secp256k1.v4.loadBytePoints [] secp256k1.v4.loadBytePoints.impl]
    [FuncUnfold secp256k1.v4.computeBytePoints [] secp256k1.v4.computeBytePoints.impl]
    [FuncUnfold secp256k1.v4.computeWindow [] secp256k1.v4.computeWindow.impl]
    [FuncUnfold secp256k1.v4.windowToAffine [] secp256k1.v4.windowToAffine.impl]
    [FuncUnfold secp256k1.v4.makeJacobianG [] secp256k1.v4.makeJacobianG.impl] :
    {{ BytePointsOnce GF }}
      (App (Val #(functions secp256k1.v4.s256BytePoints [])) (Val #()))
    {{ (t : Loc) (T : List (GoArray secp256k1.v4.JacobianPoint 256)), RET #t;
        t ↦□ (array.mk 32 T : secp256k1.v4.bytePointTable) ∗ ⌜TableRep T⌝ }} := by
  wp_start as #HO
  unfold BytePointsOnce
  icases HO with ⟨#Hpkg, #HO⟩
  wp_auto
  wp_apply (wpOnceDo (globalAddr secp256k1.v4.s256BytePointsOnce) (BytePointsUnset GF)
    (BytePointsReady GF) (functions secp256k1.v4.loadBytePoints [])) $$ [] as HQ
  · iframe #
    imodintro
    iintro %Φ' HP HΦ'
    iapply (wpLoadBytePoints A B G) $$ HP HΦ'
  unfold BytePointsReady
  icases HQ with ⟨%t, %T, #Hd, #Ht, %HT⟩
  wp_auto
  iapply HΦ
  iframe #
  ipureintro
  exact HT

end once

end TxscriptSecp
end Perennial
