import BtcLean.Impl.ISA.X86.ExecuteStep
import BtcLean.Impl.ISA.X86.NextSuccessAccess

/-!
  # The x86-64 Step frame for a variable-width token

  Step pushes the return address to its continuation at frame offset
  120. Next saves BP at 112. A push also spills the receiver at 128,
  and a prefixed push spills the opcode record at 80.

  Checked claims:
  * The stack, engine and table layout supplies the permissions for
    each successful Next path, including both extra spill slots.
  * The Step prologue preserves the tokenizer input at any live
    byte offset in the selected script.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t : State}

/-- The Step frame and the engine's tokenizer are accessible
and separated from the live script, tables and barrier. -/
structure StepAccess (p : Permissions) (sp vm g data : Word) (bytes : List UInt8) : Prop where
  /-- The linked Step image is executable. -/
  step : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size
  /-- The tokenizer can execute at the linked call target. -/
  next : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size
  /-- Saved links and spill slots are readable. -/
  read : UserSpan p.readable sp 440
  /-- The frame has room for the two prologues and all push spills. -/
  write : UserSpan p.writable sp 440
  /-- The engine fields including its embedded tokenizer are readable. -/
  engine : UserSpan p.readable vm 440
  /-- The embedded tokenizer can publish its result. -/
  publish : UserSpan p.writable (vm + 176) 88
  /-- The engine and the stack do not overlap. -/
  apart : DisjointRead sp 440 vm 440
  /-- Both entries can read the goroutine's stack guard. -/
  guard : UserSpan p.readable (g + 16) 8
  /-- The guard survives the Step prologue. -/
  outside : DisjointRead sp 440 (g + 16) 8
  /-- The script and the selected record are readable at every byte offset. -/
  lookup : ∀ i (lt : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]
  /-- Neither prologue can overwrite the script or the tables. -/
  tables : OutsideTables sp 440 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- Publishing a token preserves the script and tables. -/
  safe : OutsideTables (vm + 176) 88 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The write barrier can be tested on either publication path. -/
  barrier : UserSpan p.readable btcdAMD64Barrier 4
  /-- The barrier does not overlap the stack. -/
  stackFlag : DisjointRead sp 440 btcdAMD64Barrier 4
  /-- The barrier does not overlap the tokenizer. -/
  flag : DisjointRead (vm + 176) 88 btcdAMD64Barrier 4

/-- Writable spans miss executable bytes under the protected-code rule. -/
theorem missesText {a b : Word} {n k : Nat}
    (write : UserSpan p.writable a n) (text : UserSpan p.executable b k) :
    DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := (write.2 _ inside).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi).2 bad

/-- Step's writes preserve its linked instructions. -/
theorem StepAccess.stepApart (h : StepAccess p sp vm g data bytes) :
    DisjointRead sp 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size :=
  missesText h.write h.step

private theorem slot (h : StepAccess p sp vm g data bytes)
    (off : Nat) (fits : off + 8 ≤ 440) :
    StackSlot (sp + word off) (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length :=
  ⟨(h.apart.field 176 88 (by decide)).storeField off 8 fits,
    h.tables.field off 8 fits, h.stackFlag.storeField off 8 fits⟩

private theorem savedInput (h : StepAccess p sp vm g data bytes)
    (input : Input m (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap) :
    Input (stepStores m sp vm) (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap :=
  (((input.spill (slot h 368 (by decide)) (sp + 400)).spill (slot h 384 (by decide)) vm).spill
    (slot h 360 (by decide)) (vm + 176)).spill (slot h 120 (by decide))
      (btcdAMD64EngineStepBase + 165)

/-- The live Step frame, slice and guard suffice for the checked
Next call, even when the opcode selects a prefixed push. -/
theorem StepAccess.push (h : StepAccess p sp vm g data bytes)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < sp.toNat)
    (input : Input m (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (top : r 4 = sp + 120) (tok : r 0 = vm + 176) (thread : r 14 = g)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    Next.PushAccess p r (stepStores m sp vm) data bytes pos cap lt := by
  have keep := stepStores_framed m sp vm
  have away := missesText h.write h.next
  have bp : r 4 - 8 = sp + 112 := by rw [top, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have save : Next.frame (r 4) + 120 = sp + 128 := by
    simp only [Next.frame, top, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saved : Next.frame (r 4) + 72 = sp + 80 := by
    simp only [Next.frame, top, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have entry : Next.EntryAccess p r := by
    refine ⟨h.next, by rw [thread]; exact h.guard, ?_, ?_, ?_, ?_⟩
    · rw [bp]
      exact h.write.field 112 8 (by decide)
    · rw [bp]
      exact h.read.field 112 8 (by decide)
    · rw [top]
      exact h.read.field 120 8 (by decide)
    rw [tok]
    exact h.engine.field 176 88 (by decide)
  refine ⟨bound, fits, limit, entry, h.lookup pos lt, ?_, ?_, ?_, h.barrier,
    keep.mapped away mapped, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, lo, hi⟩
  · rw [tok]
    exact h.publish
  · rw [save]
    exact h.write.field 128 8 (by decide)
  · rw [saved]
    exact ⟨h.write.field 80 8 (by decide), h.read.field 80 8 (by decide)⟩
  · rw [thread, top, keep _ _ h.outside]
    exact enough h.write room (by decide)
  · rw [top, stepStores, Scan.read_eight]
    decide
  · rw [tok, top]
    exact (h.apart.flip.storeField 176 88 (by decide)).field 120 8 (by decide)
  · rw [tok]
    exact savedInput h input
  · rw [tok, bp]
    exact slot h 112 (by decide)
  · rw [tok, save]
    exact slot h 128 (by decide)
  · rw [tok, saved]
    exact slot h 80 (by decide)
  · rw [tok]
    exact h.safe
  · rw [tok]
    exact h.flag
  · rw [bp]
    exact away.storeField 112 8 (by decide)
  · rw [tok]
    exact missesText h.publish h.next
  · rw [save]
    exact away.storeField 128 8 (by decide)
  rw [saved]
  exact away.storeField 80 8 (by decide)

end BtcLean.Impl.ISA.X86.Execute
