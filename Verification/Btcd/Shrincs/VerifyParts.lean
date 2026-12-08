import Shrincs.Code

/-!
  # Pieces of verification: the context prefix and the index width

  `contextPrefix(ctx)` returns the two bytes `0x00 ‖ len(ctx)` and
  `leafIndexSize(depth)` the byte width `(min(depth, 64) + 7) / 8` of a
  stateful leaf index. This module proves both, and states the one more Go
  operation verification needs that the pinned Perennial leaves open:
  `ArrayEqSemantics`, the equality of two 16-byte arrays, which Go defines
  element by element. Perennial's array semantics has a `CheckComparable`
  step for arrays but no `GoEquals` step, so the comparison of the
  recovered root with the public key's cannot be evaluated without it. The
  hypothesis is stated for the unnamed type `[16]byte` only. It does not
  follow from `go.Semantics`, but it is consistent with it:
  `semanticsHypotheses_consistent` (in `SemanticsConsistent.lean`) shows it
  holds in a model of `go.Semantics` built from any model of `go.Semantics`
  and the code assumptions with an idempotent underlying-type function, and
  `SemanticsGuard.lean` pins its statement.

  Checked claims:
  - `sdiv_add7_8`: Go's `(x + 7) / 8` for `x < 256` is the natural
    number quotient.
  - `boundMessage_eq`: the bytes of Go's four-slice message are the spec's
    bound message.
  - `node_eq_decide`: equality of 16-byte arrays is the spec's `==`.
  - `wpContextPrefix`: the result holds `[0, len(ctx) mod 256]`.
  - `wpLeafIndexSize`: the result is `(min depth 64 + 7) / 8`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8 toU8_ofU8 toU8_append)
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- **Equality of 16-byte arrays.** Comparing two `[16]byte` values steps to
whether they are equal. -/
def ArrayEqSemantics : Prop :=
  ∀ (v1 v2 : GoArray w8 16),
    ⟦GoOp GoEquals (go.ArrayType 16 go.byte), (#v1, #v2)⟧ ⤳[under] #(decide (v1 = v2))

end

/-- For `x < 256`, Go's `int` expression `(x + 7) / 8` is the natural number
`(x + 7) / 8`. -/
theorem sdiv_add7_8 (x : Nat) (hx : x < 256) :
    BitVec.sdiv (W64 (x : Int) + W64 7) (W64 8) = W64 (((x + 7) / 8 : Nat) : Int) := by
  have h1 : (W64 (x:Int) + W64 7) = BitVec.ofNat 64 (x + 7) := by
    apply BitVec.eq_of_toNat_eq; simp [W64]
  have h3 : (W64 (((x+7)/8 : Nat) : Int) : w64) = BitVec.ofNat 64 ((x+7)/8) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have hm1 : (BitVec.ofNat 64 (x + 7)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  have hm2 : (BitVec.ofNat 64 8).msb = false := by decide
  rw [h1, show (W64 8 : w64) = BitVec.ofNat 64 8 from rfl, h3, BitVec.sdiv_eq, hm1, hm2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.udiv_eq, BitVec.toNat_udiv]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x + 7 < 2 ^ 64), Nat.mod_eq_of_lt (by norm_num : 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (x + 7) / 8 < 2 ^ 64)]

/-- The Go message `[0, len(ctx)] ‖ ctx ‖ root[:] ‖ msg`, for a 16-byte root, is
the spec's `contextPrefix ctx ++ (root ++ msg)`. -/
theorem boundMessage_eq (n : Int) (c sf m : List UInt8) (hn : n = c.length)
    (hsf : sf.length = 16) :
    toU8 [[W8 0, W8 n], ofU8 c, List.take 16 (ofU8 sf), ofU8 m].flatten =
      BtcLean.Shrincs.contextPrefix c ++ (sf ++ m) := by
  subst hn
  have h2 : toU8 [W8 0, W8 (c.length : Int)] = [UInt8.ofNat 0, UInt8.ofNat c.length] := by
    simp only [toU8, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor
    · rfl
    · apply UInt8.toBitVec_inj.mp
      simp [W8]
      rfl
  rw [List.take_of_length_le (by simp [ofU8, hsf])]
  rw [List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_nil,
    List.append_nil, toU8_append, toU8_append, toU8_append, h2, toU8_ofU8, toU8_ofU8, toU8_ofU8]
  simp only [BtcLean.Shrincs.contextPrefix, BtcLean.Shrincs.toBytesBE, List.nil_append,
    List.cons_append]

/-- Go's comparison of two 16-byte arrays is the spec's `==` on their
bytes. -/
theorem node_eq_decide (a b : List UInt8) :
    decide ((array.mk 16 (ofU8 a) : GoArray w8 16) = array.mk 16 (ofU8 b)) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have : (array.mk 16 (ofU8 a) : GoArray w8 16) ≠ array.mk 16 (ofU8 b) := by
      intro he
      apply h
      have := congrArg (fun x : GoArray w8 16 => toU8 x.arr) he
      simp only [toU8_ofU8] at this
      exact this
    simp [this, h]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`contextPrefix` is `0x00 ‖ len(ctx)`.** `contextPrefix(ctx)` returns a
fresh slice holding the byte 0 and the low byte of the length of `ctx`. -/
theorem wpContextPrefix (K : ShrincsCode) (ctx : GoSlice) :
    {{ (True : IProp GF) }}
      (App (Val (@! contextPrefix)) (Val #ctx))
    {{ (s : GoSlice), RET #s; s ↦* [W8 0, W8 (sint.Z ctx.len)] }} := by
  have := K.contextPrefix_unfold
  wp_start
  wp_auto
  wp_apply wp_slice_literal [W8 0, W8 (sint.Z ctx.len)]
  isplitr
  · ipureintro; rfl
  iintro %p ⟨Hp, -⟩
  wp_auto
  iapply HΦ $$ Hp

/-- **`leafIndexSize` is `ceil(min(depth, 64) / 8)`.** `leafIndexSize(depth)`
returns `(min depth 64 + 7) / 8` as an `int`. -/
theorem wpLeafIndexSize (K : ShrincsCode) (depth : w8) :
    {{ (True : IProp GF) }}
      (App (Val (@! leafIndexSize)) (Val #depth))
    {{ RET #(W64 ((min depth.toNat 64 + 7) / 8 : Nat)); True }} := by
  have := K.leafIndexSize_unfold
  have hmin := (go.PredeclaredSemantics.min_unfold 2 go.uint8).func_unfold
  simp only [List.replicate] at hmin
  wp_start
  wp_auto
  rw [hmin]
  wp_auto
  by_cases h : uint.Z depth < uint.Z (W8 64)
  · simp only [h, _root_.decide_true]
    wp_auto
    have hd : depth.toNat < 64 := by simpa [uint.Z] using h
    rw [show uint.Z depth = ((depth.toNat : Nat) : Int) from rfl,
      sdiv_add7_8 _ depth.isLt, Nat.min_eq_left hd.le]
    iapply HΦ; itrivial
  · simp only [h, decide_false]
    wp_auto
    have hd : 64 ≤ depth.toNat := by
      have : ¬ depth.toNat < 64 := by simpa [uint.Z] using h
      omega
    rw [show uint.Z (W8 64) = ((64 : Nat) : Int) from rfl, sdiv_add7_8 64 (by norm_num),
      Nat.min_eq_right hd]
    iapply HΦ; itrivial

end
end ShrincsGo
end Perennial
