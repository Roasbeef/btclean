import BtcLean.Impl.ISA.RV64.VerifySavedWitnessResponder
import BtcLean.Impl.ISA.RV64.VerifyWitnessNumeric
import BtcLean.Impl.ISA.Spend.SavedExample

/-!
  # A closed RV64 Core return for the P2SH copy example

  Reuse the mapped OP_1 fixture and exchange the script arguments.
  The caller enables P2SH and supplies no witness. This exercises
  the stack copy even though the locking script is empty.

  Checked claims:
  * The linked verifier agrees with scriptCheck for the selected
    input zero, with no runtime or entry assumptions left open.
  * The checked return accepts after four allocations, both pairs
    of zero fills and all four matching sized deletes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySavedWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Verify
open VerifyWitness (permissions memory sp low fill live kept text away outside)
open Eval.Numeric (Both Success ViaNew)

set_option maxRecDepth 16384

/-- The caller uses OP_1 as scriptSig, the empty script as scriptPubKey
and sets just the P2SH flag. -/
def regs : Nat → Word
  | 10 => VerifyWitness.regs 11
  | 11 => VerifyWitness.regs 10
  | 13 => 1
  | j => VerifyWitness.regs j

/-- Both template functions and sized delete remain available after
the interpreter. The caller's flag bits and omitted witness agree
with the selected transaction input. -/
theorem suffix : Suffix permissions live live memory 0 sp low 0x6028 regs
    SavedExample.flags (SavedExample.tx.inputWitness SavedExample.index) :=
  ⟨fun _ h => h, kept (by decide +kernel), text 13 rfl (by decide +kernel),
    text 15 rfl (by decide +kernel), text 16 rfl (by decide +kernel),
    ⟨kept (by decide), away (by decide), outside (by decide)⟩,
    ⟨kept (by decide), away (by decide), outside (by decide)⟩,
    fun _ => SavedExample.emptyWitness, (fun h => by cases h),
    ⟨kept (by decide), away (by decide)⟩, ⟨kept (by decide), fun _ => kept (by decide)⟩,
    kept (by decide), by decide, by decide, (fun h => by cases h), by decide⟩

/-- The empty locking prevector, verifier, guard and caller frame
remain live through both evaluations and all four sized deletes. -/
theorem legacy : Legacy permissions live live memory 0 sp low 0x6028 regs := by
  refine ⟨fun _ h => h, kept (by decide +kernel), kept (by decide +kernel),
    ⟨kept (by decide), away (by decide), outside (by decide)⟩, kept (by decide +kernel),
    ?_, suffix.cell, suffix.key.1, suffix.length, suffix.frame.1, suffix.frame.2, suffix.release⟩
  intro off member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    exact ⟨kept (by decide), away (by decide), outside (by decide)⟩

/-- The exchanged script arguments leave the numeric interpreter's
frame, error pointer and OP_1 dispatch inputs unchanged. -/
theorem numeric : Numeric permissions live memory coreRV64EvalScriptBase
    sp low 0x6028 0xc0ffee regs 1 := by
  exact { VerifyWitness.numeric with
    number := { VerifyWitness.serializer with stack := rfl }
    move := { VerifyWitness.insertion with stack := rfl } }

/-- The concrete run records both interpreter calls, all runtime
interactions and the caller-visible return. -/
def Run (ok : Bool) : Prop :=
  ∃ s t u v w z,
    Memset.Via permissions fill respond [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, regs, memory⟩ s ∧
    EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 224 (regs 10) 216 s ∧
    Both permissions live respond (coreRV64EvalScriptBase + 1318) low 0x5500 0x5600 s t ∧
    Success permissions live s.regs s.mem low (child sp) 1 0x5500 0x5600 t ∧
    Unlocked live 0 sp low 0x6028 0xc0ffee regs memory [81] 0x5500 0x5600 t ∧
    ViaNew permissions (betweenCalls (sourceLive live 0x5500 0x5600) sp) respond
      coreRV64OperatorNewBase (coreRV64VerifyScriptBase + 748)
      sp 24 0x5700 t u ∧
    StackMove.Allocation (sourceLive live 0x5500 0x5600) permissions 0x5700 ∧
    ViaNew permissions (betweenCalls (vectorLive live 0x5500 0x5600 0x5700) sp) respond
      coreRV64OperatorNewBase (coreRV64VerifyScriptBase + 772)
      sp 1 0x5800 u v ∧
    Number.Allocation (vectorLive live 0x5500 0x5600 0x5700) permissions 0x5800 ∧
    Memset.Via permissions fill respond [sp + 345, sp + 386] v w ∧
    EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 w ∧
    CheckedTrace permissions w z ∧
    Decision coreRV64VerifyScriptBase sp 0x6028 regs z.mem ok z ∧
    ThroughBoth permissions live respond coreRV64VerifyScriptBase sp 0x5500 0x5600 0x5700 0x5800 z
      (Returned regs live memory sp low ok (finalCode ok))

/-- On input zero of the three-input transaction the checked
VerifyScript return agrees with the independent scriptCheck. -/
theorem agrees : Run (Script.scriptCheck SavedExample.flags SavedExample.coins
    SavedExample.index SavedExample.tx) := by
  obtain ⟨s, t, u, v, w, z, buf, fresh, dst, ptr, path, first, run, done, unlocked,
      vector, alloc, copied, byteAlloc, rest⟩ :=
    Verify.returns_savedEmpty (n := 1) (r := regs) (flags := SavedExample.flags)
      (bias := 0) (canary := 0xc0ffee) (guard := 0x6028) (data := regs 10) (stop := 0x3001)
      SavedExample.ordered SavedExample.selected SavedExample.spent SavedExample.pk SavedExample.sig
      (by decide) (by decide) rfl VerifyWitness.loaded VerifyWitness.frames
      VerifyWitness.environment fills VerifyWitness.ready rfl (by decide) VerifyWitness.locking
      (away (by decide)) (VerifyWitness.readable (by decide)) (VerifyWitness.access (by decide))
      numeric legacy VerifyWitness.unlocking (by decide) suffix rfl
      (fun s _ _ => allocations s) (copy _ _) (byte _ _) (deletes _ _)
  obtain ⟨rfl, rfl⟩ := pointers run
  obtain rfl := savedPtr vector
  obtain rfl := copiedPtr copied
  exact ⟨s, t, u, v, w, z, path, first, run, done, unlocked, vector, alloc, copied, byteAlloc, rest⟩

/-- The closed RV64 Core run accepts the shared example. -/
theorem savedRun : Run true := by
  rw [← SavedExample.accepted]
  exact agrees

end BtcLean.Impl.ISA.RV64.VerifySavedWitness
