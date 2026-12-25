import BtcLean.Impl.ISA.X86.InterpreterNumberPush
import BtcLean.Impl.ISA.X86.InterpreterSlice
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The code of OP_1NEGATE and OP_1 to OP_16 on x86-64

  The number is the opcode minus 0x50.

  Checked claims:
  * The handler passes this number to the first call.
  * The rest of the code is the common push of a number.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def raw := isa_region coreAMD64EvalScript 2232 72

private def smallCode := raw.val

private def part : Slice := ⟨2232, smallCode, _, by decide +kernel, raw.property⟩

variable {p : Permissions} {m : Memory} {fs sp : Word} {E : EvalCall}
  {r g : Nat → Word} {f : Flags} {op : UInt8}

/-- The number of the opcode. -/
private theorem smallValue (low : 0x4f ≤ op.toNat) (high : op.toNat ≤ 0x60) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (word op.toNat + 18446744073709551536#64)))) =
        BitVec.ofInt 64 ((op.toNat : Int) - 80) := by
  generalize op.toNat = n at *
  interval_cases n <;> decide

/-- The push after the first call. -/
theorem smallPush (fixed : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (slot : g 3 = E.sp + 352#64) (room : StackRoom p 65760 1856 0 E.sp) :
    PushCode p fs E 352#64 g (evalEntry + 2253) (evalEntry + 2268) (evalEntry + 638) := by
  intro w site linked vecAt
  obtain ⟨pcW, r, f, m, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans fixed
  have r3 := regs.1.trans slot
  have r12 := regs.2.2.1.trans script
  refine enterSlice part smallCode 21 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, r3, vecAt]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, ?_⟩
  intro x site linked vecAt null
  obtain ⟨pcW, r', f, m, fsW⟩ := x
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans r5
  have r12 := regs.2.2.1.trans r12
  refine enterSlice part smallCode 36 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, null, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, r5, r12, rfl⟩

/-- The handler up to the first call. -/
theorem smallEnter (low : 0x4f ≤ op.toNat) (high : op.toNat ≤ 0x60) (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 E.sp) (top : r 4 = E.sp) (frame : r 5 = E.sp + 1840#64)
    (script : r 12 = E.script) (code : r 6 = word op.toNat) :
    CheckedArrives p ⟨evalEntry + 2232, r, f, m, fs⟩ (fun t => ∃ g,
      Calling E.sp fs g m coreAMD64ScriptNumBase (evalEntry + 2253) t ∧
      t.regs 7 = E.sp + 352#64 ∧ t.regs 6 = BitVec.ofInt 64 ((op.toNat : Int) - 80) ∧
      PushCode p fs E 352#64 g (evalEntry + 2253) (evalEntry + 2268) (evalEntry + 638)) := by
  refine enterSlice part smallCode 0 linked rfl (by decide) fun mapped ex => ?_
  x86_steps 1 mapped ex room [top, frame, code]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, smallValue low high,
    smallPush frame script rfl room⟩

end BtcLean.Impl.ISA.X86.Interpreter
