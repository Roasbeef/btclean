import Shrincs.SemanticsConsistent
import Shrincs.Verify

/-!
  # Guard the Go verifier's semantics and ownership

  Pin the conversion contracts, including those for the four-lane path.
  Apply the verifier theorem to the extended model and check the whole
  triple so that a change to the package state also fails this guard.
  The pointer and wide array conversions remain explicit hypotheses.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo
namespace SemanticsModel

section props
variable [GooseExts] [GoLocalContext] [GoGlobalContext]

-- `SliceU32Semantics` is exactly the three steps, for `[]elem` and
-- `[n]elem` only.
example : SliceU32Semantics ↔
    ((∀ (elem : go.GoType) (p hi : val) (lo : w32),
        ⟦Slice (go.SliceType elem), (p, #lo, hi)⟧ ⤳[under]
          (Slice (go.SliceType elem) (p, #(W64 (uint.Z lo)), hi))) ∧
      (∀ (elem : go.GoType) (p : val) (lo : w64) (hi : w32),
        ⟦Slice (go.SliceType elem), (p, #lo, #hi)⟧ ⤳[under]
          (Slice (go.SliceType elem) (p, #lo, #(W64 (uint.Z hi))))) ∧
      (∀ (n : Int) (elem : go.GoType) (p hi : val) (lo : w32),
        ⟦Slice (go.ArrayType n elem), (p, #lo, hi)⟧ ⤳[under]
          (Slice (go.ArrayType n elem) (p, #(W64 (uint.Z lo)), hi)))) :=
  ⟨fun h => ⟨h.low, h.high, h.lowArray⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

-- `ArrayEqSemantics` is exactly `==` on `[16]byte`.
example : ArrayEqSemantics = ∀ (v1 v2 : GoArray w8 16),
    ⟦GoOp GoEquals (go.ArrayType 16 go.byte), (#v1, #v2)⟧ ⤳[under] #(decide (v1 = v2)) :=
  rfl

end props

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

-- `SliceToNodeContract` is exactly the triple for `node(s)` on 16 bytes.
example : SliceToNodeContract (GF := GF) = ∀ (s : GoSlice) (bs : List w8) (dq : DFrac),
    bs.length = 16 →
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte) node.ty))) (Val #s))
    {{ RET #(array.mk 16 bs : GoArray w8 16); s ↦*{dq} bs }} :=
  rfl

-- Guard both conversions added by the four-lane verifier.
example (n : Nat) : SliceToBytesContract (GF := GF) n =
    ∀ (s : GoSlice) (bs : List w8) (dq : DFrac), bs.length = n →
      {{ (s ↦*{dq} bs : IProp GF) }}
        (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte)
          (go.GoType.ArrayType n go.byte)))) (Val #s))
      {{ RET #(array.mk n bs : GoArray w8 n); s ↦*{dq} bs }} := rfl

example : SliceToNodePtrContract (GF := GF) = ∀ (s : GoSlice), 16 ≤ sint.Z s.len →
    {{ (True : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte)
        (go.GoType.PointerType node.ty)))) (Val #s))
    {{ RET #s.ptr; True }} := rfl

-- Check the exact precondition as well as the binders, including chainEnds.
open TxscriptHash.S256Go TxscriptCrypto
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : TxscriptHash.S256Go.Sha256Code) (E : TxscriptHash.S256Go.GenericSha256Executed)
    (M : Sha256MarshalCode)
    (hR : @TxscriptHash.S256Go.RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (hp : @SliceToNodePtrContract _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice))
    (ha : @SliceToBytesContract _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU) 560)
    (hb : @SliceToBytesContract _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU) 512) : True := by
  obtain ⟨-, K', KS', E', M', HS, HC, HE⟩ := semanticsHypotheses_consistent hU K KS E M
  let semExt := semanticsExtend nodeOfSlice hU
  let hExt : HeapGS hlc GF := extendHeapGS hG nodeOfSlice
  let _ : go.Semantics := semExt
  have := fun (msg sig ctx : GoSlice) (m s c : List UInt8) (ds dq : DFrac) (hdq : ✓ dq) (pk : Loc)
      (pkSeed slRoot sfRoot : List UInt8) (hps : pkSeed.length = 16)
      (hsl : slRoot.length = 16) (hsf : sfRoot.length = 16) =>
    (@wpVerify_of _ _ _ _ hlc GF hExt
      semExt K' KS' E' hR M' HS HC hp ha hb HE msg sig ctx m s c ds dq hdq pk
      pkSeed slRoot sfRoot hps hsl hsf :
      {{ (sha256Pkg ∗ chainEndsState ∗ msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
          pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot : IProp GF) }}
        (App (App (App (App (Val (@! Verify)) (Val #msg)) (Val #sig)) (Val #ctx)) (Val #pk))
      {{ RET #(BtcLean.Shrincs.shrincsVerify m s c (pkSeed ++ slRoot ++ sfRoot));
          msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
          pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot }})
  trivial

end heap
end SemanticsModel
end ShrincsGo
end Perennial
