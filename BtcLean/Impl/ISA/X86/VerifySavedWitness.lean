import BtcLean.Impl.ISA.X86.VerifySavedWitnessResponder

/-!
  # A concrete x86-64 return with a nonempty saved stack

  Select the first of three inputs with OP_1 in scriptSig and an
  empty locking script. Reuse the original OP_1 memory, exchanging
  the two script arguments and enabling P2SH.

  Checked claims:
  * The verifier executes the two interpreters and the saved stack
    copy with the four concrete allocation addresses.
  * The two stacks are destroyed in reverse order. The caller gets
    the independent scriptCheck verdict and the zero success code.
-/

namespace BtcLean.Impl.ISA.X86.VerifySavedWitness

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Spend
open VerifyWitness (permissions live sp low memory held)

set_option maxRecDepth 65536

/-- Swapping the script arguments leaves the serializer and stack
move frames, table and thread canary available for the first call. -/
theorem push : Verify.PushInputs permissions live memory coreAMD64EvalScriptBase sp low
    0x6000 0xc0ffee regs 1 := by
  have old := VerifyWitness.push
  exact { old with
    number := { old.number with stack := rfl }
    move := { old.move with stack := rfl } }

/-- All initialized static guards remain live outside the nested calls. -/
theorem guards : Verify.SavedGuards live 0 low := by
  rintro a (rfl | rfl | rfl | rfl)
  all_goals
    exact ⟨held (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩

/-- The verifier retains the other prevector for the second call
and the caller requests P2SH without witness or policy checks. -/
theorem suffix : Verify.Suffix permissions live live memory 0 sp low 0x6000 regs
    SavedExample.flags (SavedExample.tx.inputWitness SavedExample.index) := by
  exact { VerifyWitness.suffix with
    script := ⟨held (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
    omitted := fun _ => SavedExample.emptyWitness
    vector := fun h => False.elim (Bool.false_ne_true h)
    flag := rfl
    bit := rfl
    valid := fun _ => rfl
    off := rfl }

/-- The checked verifier path has four fixed heap addresses and
the matching releases. It ends at the replay caller's return PC. -/
def Run (ok : Bool) : Prop :=
  ∃ s t u y,
    CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, regs, .unknown, memory, 0x6000⟩ s ∧
    Eval.Numeric.Both permissions live respond (coreAMD64EvalScriptBase + 1094) low
      0x5500 0x5600 s t ∧
    Verify.ViaCopies permissions live respond coreAMD64VerifyScriptBase sp
      0x5500 0x5600 0x5700 0x5800 t u ∧
    Verify.SavedStorage permissions live 0x5500 0x5600 0x5700 0x5800 ∧
    CheckedTrace permissions u y ∧
    Verify.ThroughSaved permissions live respond coreAMD64VerifyScriptBase sp
      0x5500 0x5600 0x5700 0x5800 y
      (Verify.Returned regs live memory sp low 0x6000 0x5000 ok (Verify.finalCode ok))

/-- The linked verifier's concrete Boolean agrees with the selected
input's scriptCheck after the four checked releases. -/
theorem agrees : Run (Script.scriptCheck SavedExample.flags SavedExample.coins
    SavedExample.index SavedExample.tx) := by
  obtain ⟨s, t, u, y, buf, src, dst, ptr, path, run, copy, alloc, rest⟩ :=
    Verify.returns_savedEmpty SavedExample.ordered SavedExample.selected SavedExample.spent
      SavedExample.sig SavedExample.pk (n := 1) (by decide) (by decide) rfl
      VerifyWitness.context VerifyWitness.ready (r := regs) rfl VerifyWitness.incoming
      rfl rfl VerifyWitness.locking VerifyWitness.empty
      (separate (by decide) (by decide) (by decide)) push guards suffix
      (fun s _ _ => allocations s) (copyHeap memory) (deletes memory)
  obtain ⟨rfl, rfl⟩ := pointers run
  obtain ⟨rfl, rfl⟩ := copied copy
  exact ⟨s, t, u, y, path, run, copy, alloc, rest⟩

/-- The selected OP_1 input is accepted with zero status and a
restored caller after freeing the saved and original stacks. -/
theorem savedRun : Run true := by
  rw [← SavedExample.accepted]
  exact agrees

end BtcLean.Impl.ISA.X86.VerifySavedWitness
