import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReader

/-!
  # Returning to the inline deletion loop

  The read result selects the same loop for every pattern size.
  The local result never spills while processing at most 25 bytes.

  Checked claims:
  * deleteAdvance takes a successful read back to the copy loop.
  * deleteEnd takes the empty read to the count test.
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


/-- A successful reader call returns to the inline append loop with
the old cursor as the beginning of the range yet to be copied. -/
theorem deleteAdvance
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : DeleteRegs r q (lockAt idx) len removed) (success : q 10 = 1) (fit : len ≤ 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 308, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 114 ∧
      DeleteRegs r t.regs (lockAt idx) len removed ∧ t.mem = m) := by
  have bound : (word len).toNat ≤ 25 := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact fit
  have capVal : (28 : Word).toNat = 28 := rfl
  obtain ⟨⟨top, gp, tp, pat, obj⟩, pos, found, cap, old, stop, op⟩ := regs
  rv_window mapped ex
  rw [success, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top, cap, old]
  refine ⟨access (by decide), _, .refl, ?_, ?_, rfl⟩
  · simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  exact ⟨⟨top, gp, tp, pat, obj⟩, pos, found, cap, old, stop, op⟩

/-- At the end of the script the read returns false and reaches
the branch on the deletion count. -/
theorem deleteEnd
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (fail : q 10 = 0) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 308, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 536 ∧ t.regs = q ∧ t.mem = m) := by
  rv_window mapped ex
  rw [fail]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
