import SailExecuteKeyBooleanGrant

/-!
  # Pairing the two representations of a Script Boolean

  An unequal comparison supplies an empty slice directly. Only a
  match traverses the allocator and writes the one byte. Carry both
  paths to the same linked store site.

  Checked claims:
  * The measured comparison bit selects the true allocation or
    nil slice and reaches the original publication state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open EngineWitness.KeyHash (EqualCode Compared ReadyEqual)
open Execute (unequalNil)

set_option maxRecDepth 65536

variable {h : List UInt8} {key : Script.Token} {s v : State}

/-- The original readiness state and its paired instructions select
the same equality branch on the actual returned bit. -/
def BooleanReady (s t : State) : Prop :=
  ReadyEqual s t ∧
    if s.regs 10 = 1 then TrueAllocated s t
    else Relation.ReflTransGen (PairedIn ram BooleanImages) s t

/-- After the equality return, the caller prepares the appropriate
empty or one-byte slice under the paired policy. -/
theorem booleanReady (seen : Compared h key v s) (code : EqualCode v.mem) :
    ∃ t, BooleanReady s t := by
  rcases seen.2.2.2.2.2.2.1 with no | yes
  · have image := code.after seen.kept
    obtain ⟨t, run, pc, sp, thread, data, len, mem⟩ :=
      unequalNil (p := booleanPolicy) image.equal.1 (member_access .equal image.equal.2.1) no
    rw [← seen.2.1] at run
    obtain ⟨checked, paired⟩ := booleanStep (booleanLoaded image) run (by rw [pc]; decide)
    have notOne : s.regs 10 ≠ 1 := by rw [no]; decide
    refine ⟨t, ⟨?_, pc, sp.trans seen.2.2.1, thread.trans seen.2.2.2.1, ?_,
      len.trans no.symm⟩, ?_⟩
    · rw [ite_eq_right notOne]
      exact ⟨checked, mem⟩
    · rw [no]
      exact data
    rw [ite_eq_right notOne]
    exact paired
  obtain ⟨t, paired, path, pc, sp, thread, data, len, mem⟩ := allocateTrue seen code yes
  refine ⟨t, ⟨?_, pc, sp, thread, ?_, len.trans yes.symm⟩, ?_⟩
  · rw [ite_eq_left yes]
    exact ⟨path, mem⟩
  · rw [yes]
    exact data
  rw [ite_eq_left yes]
  exact paired

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanReady

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
