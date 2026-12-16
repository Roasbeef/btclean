import SailExecuteKeyCompareText

/-!
  # Recovering the executable comparison images

  The charged handler retains the five pinned images
  and the caller's actual stack guard. Restrict all executions to
  those images and ordinary RAM.

  Checked claims:
  * The handler retains the mappings and the same saved guard.
  * The restricted fetches satisfy the original execution permissions.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (permissions Segment separate)
open PushFixture (ram ordinary)
open EngineWitness.KeyHash (verifierMemory EqualCode equalCodeIn)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {h : List UInt8} {signature key : Script.Token}
  {s t v : State} {tx : Tx} {input : TxIn}

/-- Every fetch and data access allowed on the paired route also
satisfies the ordinary checked client's permissions. -/
theorem compareAllowed : comparePolicy.Within permissions :=
  ⟨(images_within ram CompareImages).1, within.2⟩

/-- The checked equality code supplies all five mapped intervals
and the corresponding Sail certificates in one memory. -/
theorem compareLoaded (code : EqualCode m) : Loaded ram CompareImages m := by
  intro a bytes member
  have cert := compareFetches member
  cases member with
  | handler => exact ⟨code.handler.2.1, code.handler.1, cert⟩
  | equal => exact ⟨code.equal.2.1, code.equal.1, cert⟩
  | pop => exact ⟨code.nip.2.1, code.nip.1, cert⟩
  | jump => exact ⟨code.compareJump.2.1, code.compareJump.1, cert⟩
  | compare => exact ⟨code.compare.2.1, code.compare.1, cert⟩

/-- The original selected layout still supplies the comparison code
and stack guard after charging OP_EQUALVERIFY. -/
theorem LiteralPath.code (run : LiteralPath tx i input h signature key t v)
    (ok : Segment.Installed (verifierMemory tx.body i input input.scriptSig.code.val h)
      (EngineWitness.DigestLayout.parts i count input.scriptSig.code.val
        (Script.payToPubKeyHashScript h))) :
    EqualCode v.mem ∧ readLE v.mem (0x6000 + 16) 8 = 0x7000 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, call⟩ := run.call
  obtain ⟨_, _, _, _, _, _, _, _, _, _, entry⟩ := call.1
  have kept := entry.2.2.kept
  exact ⟨(equalCodeIn ok).after kept,
    (kept _ _ (EngineWitness.low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      (EngineWitness.DigestLayout.guardIn ok)⟩

/-- An actual decoded return in the certified intervals gives both
the original checked return and a paired return at the same PC. -/
theorem compareReturn (loaded : Loaded ram CompareImages s.mem)
    (run : Returns comparePolicy s (· = t)) :
    Returns permissions s (· = t) ∧ PairedReturnIn ram CompareImages s (· = t) := by
  refine ⟨?_, paired_end_closed ordinary compareClosed loaded run⟩
  obtain ⟨before, after, path, ret, last, same⟩ := run
  exact ⟨before, after, path.mono compareAllowed, ret, liftStep compareAllowed last, same⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.compareAllowed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.compareLoaded
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.LiteralPath.code
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.compareReturn

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
