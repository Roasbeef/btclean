import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCountTest

/-!
  # Guard check and return of the RV64 signature deletion routine

  Both publication branches join at the same guard check. The link
  and twelve saved registers are reloaded from the actual frame.

  Checked claims:
  * deleteReturn restores the caller and returns the true count in a0.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


/-- The checked epilogue verifies the guard, restores the entry
registers and returns the computed count to the original even link. -/
theorem deleteReturn
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : CountRegs r q removed) (saved : DeleteSaved r m)
    (top : r 2 = checkFrame) (even : r 1 &&& ~~~1 = r 1)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64FindAndDeleteBase + 772, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = word removed ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64FindAndDeleteBase coreRV64FindAndDelete.size) :=
    Need.some.mpr ex
  obtain ⟨stack, gp, tp, count⟩ := regs
  obtain ⟨canary, s5, s8, link, s0, s1, s2, s3, s4, s6, s7, s9, s10, s11⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack]
  erw [cell, canary, guard]
  refine ⟨access (by decide), access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 13 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  exact ⟨rfl, ⟨rfl, top.symm, gp, tp, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, count, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
