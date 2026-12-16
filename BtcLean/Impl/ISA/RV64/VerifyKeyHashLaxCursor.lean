import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxLayout
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictWide

/-!
  # RV64 scalar positions after reading the headers

  Checked claims:
  * A zero byte of the first scalar advances its own cursor without moving the second.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent compactField)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args)
variable {old : Nat → Word} {upper : Bool} {ptr stop : Word}

/-- The first scan starts by checking its count. The second scan
branches directly to the copy after consuming a final zero byte. -/
def scalarSite (upper : Bool) (n : Nat) : Word :=
  coreRV64ParseDerLaxBase + if upper then (if n = 0 then 528 else 332) else 294

/-- The lower scan preserves the upper start and length. The upper scan
preserves the marker from the first field's significant width. -/
def Other (upper : Bool) (old q : Nat → Word) : Prop :=
  if upper then q 8 = old 8 else q 22 = old 22 ∧ q 23 = old 23

/-- The live registers address precisely the unconsumed scalar digits. -/
def Cursor (upper : Bool) (r old q : Nat → Word) (ptr : Word) (n : Nat) : Prop :=
  PairHeld r q ∧ q 9 + q (index upper) = ptr ∧ q (width upper) = word n ∧ Other upper old q

/-- On a lower zero byte, the checked decrement and increment preserve
the two upper registers and return to the next length test. -/
theorem lowerStep (image : Linked m) (atByte : Cursor false r old q ptr (n + 1))
    (lt : n < 520) (access : DataAccess permissions.readable ptr 1)
    (zero : readLE m ptr 1 = 0) :
    ∃ next, CheckedTrace permissions ⟨scalarSite false (n + 1), q, m⟩
      ⟨scalarSite false n, next, m⟩ ∧ Cursor false r old next (ptr + 1) n := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨held, src, len, kept⟩ := atByte
  change q 9 + q 15 = ptr at src
  change q 12 = _ at len
  have nz := nonzero (k := n + 1) (by omega) lt
  have sub : word (n + 1) + -1 = word n := by
    rw [← offset]
    exact add_neg_cancel_right _ _
  suffices h : CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 294, q, m⟩
      (fun t => t.pc = scalarSite false n ∧ Cursor false r old t.regs (ptr + 1) n ∧ t.mem = m) by
    obtain ⟨⟨_, regs, _⟩, path, rfl, next, rfl⟩ := h
    exact ⟨regs, path, next⟩
  rv_window mapped ex
  rw [len, src, ite_eq_left (bne_iff_ne.mpr nz)]
  rv_window mapped ex
  rw [zero]
  refine ⟨access, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped 294
  rw [len, sub]
  refine ⟨_, .refl, rfl, ⟨held, ?_, rfl, kept⟩, rfl⟩
  change q 9 + (q 15 + 1) = _
  rw [← BitVec.add_assoc, src]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
