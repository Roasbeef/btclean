import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxCall

/-!
  # RV64 bounds on significant scalar widths

  Checked claims:
  * Only integers of at most 32 significant bytes reach the corresponding measured copy.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent compactField)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args)
variable {old : Nat → Word} {upper : Bool} {ptr stop : Word}

/-- A nonzero first field either reaches its measured copy call or
leaves the upper position untouched at the overflow marker. -/
theorem lowerNonzero (image : Linked m) (atByte : Cursor false r old q ptr n)
    (pos : 0 < n) (fit : n ≤ 520) (access : DataAccess permissions.readable ptr 1)
    (head : readLE m ptr 1 ≠ 0) :
    CheckedArrives permissions ⟨scalarSite false n, q, m⟩ (Decision false r old m ptr n) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨held, src, len, idx, count⟩ := atByte
  change q 9 + q 15 = ptr at src
  change q 12 = _ at len
  rw [show scalarSite false n = coreRV64ParseDerLaxBase + 294 from rfl]
  rv_window mapped ex
  rw [src, len, ite_eq_left (bne_iff_ne.mpr (nonzero pos fit))]
  by_cases short : n ≤ 32
  · have atHead : Short.Cursor false r old (put q 11 ptr) ptr n :=
      ⟨held, rfl, src, len, idx, count⟩
    obtain ⟨t, trace, pc, args, live, indexEq, lengthEq, same⟩ := Short.leftCall mapped ex
      atHead ⟨pos, short⟩ access head
    refine ⟨t, trace, live, same, ?_⟩
    rw [ite_eq_left short]
    exact ⟨pc, args, indexEq, lengthEq⟩
  rv_window mapped ex
  rw [ite_eq_left (bne_iff_ne.mpr head)]
  refine ⟨access, ?_⟩
  rv_window mapped ex
  rw [len, ite_eq_right (by simp [word]; omega)]
  refine ⟨_, .refl, held, rfl, ?_⟩
  rw [ite_eq_right short]
  exact ⟨rfl, fun _ => ⟨idx, count⟩⟩

/-- A nonzero second field either reaches the upper copy site with
the earlier marker or transfers directly to clearing. -/
theorem upperNonzero (image : Linked m) (atByte : Cursor true r old q ptr n)
    (pos : 0 < n) (fit : n ≤ 520) (access : DataAccess permissions.readable ptr 1)
    (head : readLE m ptr 1 ≠ 0) :
    CheckedArrives permissions ⟨scalarSite true n, q, m⟩ (Decision true r old m ptr n) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨held, src, len, kept⟩ := atByte
  change q 9 + q 22 = ptr at src
  change q 23 = _ at len
  rw [scalarSite, ite_eq_left rfl, ite_eq_right (by omega)]
  by_cases short : n ≤ 32
  · obtain ⟨t, trace, pc, args, live, marker, same⟩ :=
      Strict.rightCall mapped ex held src len ⟨pos, short⟩ access head
    refine ⟨t, trace, live, same, ?_⟩
    rw [ite_eq_left short]
    exact ⟨pc, args, marker.trans kept⟩
  rv_window mapped ex
  rw [src]
  refine ⟨access, ?_⟩
  rw [ite_eq_right (mt beq_iff_eq.mp head)]
  rv_window mapped ex
  rw [len, ite_eq_right (by simp [word]; omega)]
  refine ⟨_, .refl, held, rfl, ?_⟩
  rw [ite_eq_right short]
  exact ⟨rfl, by simp⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
