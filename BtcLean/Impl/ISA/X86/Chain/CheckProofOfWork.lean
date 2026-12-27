import BtcLean.Consensus.Pow.CheckProofOfWork
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.X86.Chain.SetCompact
import BtcLean.Impl.ISA.X86.Chain.UintCompare
import BtcLean.Impl.ISA.X86.Chain.UintEqual
import BtcLean.Impl.ISA.X86.Chain.UintToArith

/-!
  # The proof-of-work check in Core on x86-64

  CheckProofOfWork decodes the target of a header, tests its range, and
  compares the block hash with it.

  Checked claims:
  * `leads_checkProofOfWork`: the function returns the result of the consensus
    check for the hash, the target bits and the limit in memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r : Nat → Word}
  {f : Flags} {bits : UInt32} {hash : Hash256} {params : PowParams}

private theorem refused (h : compactNegative bits = true ∨ setCompact bits = 0 ∨
    compactOverflow bits = true ∨ params.powLimit < setCompact bits) :
    flag (params.checkProofOfWork hash bits) = 0#64 := by
  have none : params.deriveTarget bits = none := by
    rw [PowParams.deriveTarget, ite_eq_left]
    simpa [or_assoc] using h
  rw [PowParams.checkProofOfWork, none]
  rfl

private theorem compared (neg : compactNegative bits = false) (some : setCompact bits ≠ 0)
    (over : compactOverflow bits = false) (le : ¬params.powLimit < setCompact bits) :
    params.checkProofOfWork hash bits = decide (hashToNat hash ≤ setCompact bits) := by
  have : params.deriveTarget bits = .some (setCompact bits) := by
    rw [PowParams.deriveTarget, ite_eq_right]
    simp [neg, some, over, le]
  rw [PowParams.checkProofOfWork, this]

private theorem flag_zero {b : Bool} : flag b = 0#64 ↔ b = false := by cases b <;> decide

private theorem flag_test {b : Bool} : (flag b).setWidth 8 = 0#8 ↔ b = false := by
  cases b <;> decide

private theorem number_copied {a b : Word} (one : readLE heap a 8 = readLE m b 8)
    (two : readLE heap (a + 8#64) 8 = readLE m (b + 8#64) 8)
    (three : readLE heap (a + 16#64) 8 = readLE m (b + 16#64) 8)
    (four : readLE heap (a + 24#64) 8 = readLE m (b + 24#64) 8) :
    number heap a 32 = number m b 32 := by
  simp only [show 32 = 24 + 8 from rfl, show 24 = 16 + 8 from rfl, show 16 = 8 + 8 from rfl,
    number_split]
  simp only [← readLE_toNat _ _ (by decide : 8 ≤ 8), one, two, three, four]

/-- The end of the function. -/
macro "leave" code:ident : tactic =>
  `(tactic| (x_run $code; x_run $code; x_return))

set_option maxRecDepth 65536 in
/-- CheckProofOfWork returns the result of the consensus check. The caller passes
the hash on the stack. -/
theorem leads_checkProofOfWork (host : Host p lib fs)
    (code : Linked p CoreHeaderAMD64.image m) (uint : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 392#64, 392))
    (top : Shown (reads p) 8 (r 4, 8)) (src : Shown (reads p) 1 (r 4 + 8#64, 32))
    (max : Shown (reads p) 1 (r 6 + 216#64, 32))
    (two : Apart (r 4 - 392#64, 392) (r 6 + 216#64, 32))
    (bytes : Symbolic.Bytes m (r 4 + 8#64) hash.bytes) (arg : (r 7).setWidth 32 = bits.toBitVec)
    (limit : number m (r 6 + 216#64) 32 = params.powLimit) :
    Leads p lib ⟨coreAMD64CheckProofOfWorkBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64CheckProofOfWorkBase, r, f, m, fs⟩ [(r 4 - 392#64, 392)]
        fun q _ => (q 0).setWidth 8 =
          (flag (params.checkProofOfWork hash bits)).setWidth 8) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkProofOfWork
  x_run code'
  have negLive : r 4 + 18446744073709551478#64 ≠ 0#64 := host.live (by region)
  have overLive : r 4 + 18446744073709551479#64 ≠ 0#64 := host.live (by region)
  refine leads_have (fun heap => number heap (r 4 + 18446744073709551432#64) 32 = hashToNat hash)
    ((number_copied ?_ ?_ ?_ ?_).trans (number_hash bytes)) fun copy => ?_
  iterate 4 simp only [BitVec.add_assoc, addLiterals, readMemory]
  x_call leads_setCompact host uint (bits := bits) with q heap changes ⟨result, value, sign, over⟩
  have code' := code .checkProofOfWork
  x_run code'
  simp only [flag_test]
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code'
    x_call leads_uintEqual host uint with q heap changes result
    have code' := code .checkProofOfWork
    x_run code'
    refine leads_branch (fun h => ?_) fun h => ?_
    · have some : setCompact bits ≠ 0 := fun zero => by
        rw [ite_eq_left zero] at h
        exact absurd h (by decide)
      x_run code'
      simp only [flag_test]
      refine leads_branch (fun h => ?_) fun h => ?_
      · x_run code'
        x_call leads_uintToArith host uint with q heap changes ⟨result, first⟩
        have code' := code .checkProofOfWork
        x_run code'
        x_call leads_uintCompare host uint with q heap changes result
        have code' := code .checkProofOfWork
        x_run code'
        rw [result]
        simp only [sign_more_iff]
        refine leads_branch (fun h => ?_) fun le => ?_
        · leave code'
          rw [refused (.inr (.inr (.inr h)))]
        · x_run code'
          x_call leads_uintToArith host uint with q heap changes ⟨result, second⟩
          have code' := code .checkProofOfWork
          x_run code'
          x_call leads_uintCompare host uint with q heap changes result
          have code' := code .checkProofOfWork
          leave code'
          rw [blend_read_8, result]
          simp only [sign_le_iff, flag, decide_eq_true_eq, compared ‹_› some h le]
          split_ifs <;> rfl
      · leave code'
        rw [refused (.inr (.inr (.inl (by simpa using h))))]
    · leave code'
      have zero : setCompact bits = 0 := by
        by_contra some
        rw [ite_eq_right some] at h
        exact h (by decide)
      rw [refused (.inr (.inl zero))]
  · leave code'
    rw [refused (.inl (by simpa using h))]

end BtcLean.Impl.ISA.X86.Chain
