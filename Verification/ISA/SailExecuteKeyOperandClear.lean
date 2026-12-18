import SailExecuteKeyOperandLegacy

/-!
  # Both CHECKSIG object clears on the paired route

  The two 288-byte objects use the same loop and a different
  offset. The retained witness test selects the second clear.

  Checked claims:
  * The handler reaches the argument reload with the key and
    signature available at their measured locations.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.Split (regs)
open EngineWitness (separate writable)
open EngineWitness.KeyHash (checkSigSP LegacyReady Prepared)
open Execute (signatureSaved_framed clearObject nextVerifier)

set_option maxRecDepth 65536

variable {s t : State}

/-- The two object clears leave the original signature registers
and reach the actual verifier call setup. -/
theorem prepareBase (ready : LegacyReady s t)
    (program : readLE s.mem (EngineWitness.window 0 + 392) 8 = 0)
    (mapped : Text.Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig t.mem)
    (ex : TextAccess operandPolicy btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :
    ∃ u, Prepared t u ∧ CheckedTrace operandPolicy t u := by
  obtain ⟨_, start, top, _, engine, _, _, _, beginAt, stop, stores⟩ := ready
  obtain ⟨u, loop, pc, preserved, frame⟩ :=
    clearObject (sp := checkSigSP + 432) mapped ex
      (Or.inl (rfl : btcdRV64OpcodeCheckSigBase + 330 = _))
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) start stop beginAt
  have nil : readLE u.mem (EngineWitness.window 0 + 392) 8 = 0 := by
    rw [frame _ _ (separate (by decide) (by decide) (by decide)), stores]
    exact (signatureSaved_framed _ _ _ _ _ _ _
      (separate (by decide) (by decide) (by decide))).trans program
  obtain ⟨v, between, next, fresh, ptr, endAt, same⟩ :=
    nextVerifier (r := u.regs) (loop.mapped mapped ex.2) ex
      (preserved.2.2.1.trans engine) (preserved.1.trans top)
      ⟨by decide, heapRead (by decide) (by decide)⟩ nil
  change u.pc = btcdRV64OpcodeCheckSigBase + 386 at pc
  rw [← pc] at between
  have path : CheckedTrace operandPolicy t v := loop.trans between
  obtain ⟨w, last, after, regs, cleared⟩ :=
    clearObject (sp := checkSigSP + 736) (path.mapped mapped ex.2) ex
      (Or.inr (rfl : btcdRV64OpcodeCheckSigBase + 1656 = _))
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) next endAt ptr
  have all : CheckedTrace operandPolicy t w := path.trans last
  refine ⟨w, ⟨all.mono operandAllowed, after, (preserved.trans fresh).trans regs, ?_⟩, all⟩
  intro a k gap
  rw [cleared _ _ (gap.storeField 304 288 (by decide)), same]
  exact frame _ _ (gap.storeField 0 288 (by decide))

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.prepareBase

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
