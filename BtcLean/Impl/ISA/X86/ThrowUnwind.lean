import BtcLean.Impl.ISA.X86.ThrowLibrary
import BtcLean.Impl.ISA.X86.ThrowNumberCode

/-!
  # The way of the error for a number that is too long on x86-64

  The exception starts in the constructor of `CScriptNum`. The search passes
  this frame and ends in EvalScript.

  Checked claims:
  * `caught_number`: from each of the twelve calls, control continues at
    offset 23547 of EvalScript with the stack pointer and the registers of
    that call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {q : Word} {g : Nat → Word} {s : State} {o : Nat}

/-- The return address behind a call of EvalScript, as a number. -/
private theorem call_place : ∀ o ∈ numberCalls,
    (coreAMD64EvalScriptBase + word o).toNat = coreAMD64EvalScriptBase.toNat + o := by
  decide

/-- The search ends in EvalScript. -/
theorem caught_number (mem : o ∈ numberCalls) (top : s.regs 4 = q + 18446744073709551608#64)
    (link : readLE s.mem (q + 18446744073709551608#64) 8 = coreAMD64ReadNumberBase + 307)
    (saved : Slots s.mem q (throwSaved g (coreAMD64EvalScriptBase + word o)))
    (r13 : s.regs 13 = g 13) (r14 : s.regs 14 = g 14) (r15 : s.regs 15 = g 15) :
    ∃ there, caughtAt s = some (coreAMD64EvalScriptBase + 23547, there) ∧
      there 4 = q + 80#64 ∧ ∀ j ∈ calleeSaved, there j = g j := by
  simp only [Slots, throwSaved, List.forall_mem_cons] at saved
  obtain ⟨s3, s5, s12, back, -⟩ := saved
  have row : numberTables.row (coreAMD64ReadNumberBase + 307).toNat = _ := numberRow
  have none : numberTables.row (coreAMD64EvalScriptBase + word o).toNat = none :=
    (call_place o mem).symm ▸ numberRow_none o mem
  have found := (call_place o mem).symm ▸ evalRow o mem
  have start : q + 18446744073709551608#64 + 8#64 = q := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero q
  have slot (a : Nat) (b : Word) (eq : 80#64 - BitVec.ofNat 64 a = b) :
      q + 80#64 - BitVec.ofNat 64 a = q + b := by
    rw [← eq, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have first : unwind throwTables s.mem 64 (readLE s.mem (s.regs 4) 8)
      (fun j => if j = 4 then s.regs 4 + 8#64 else s.regs j) =
      unwind throwTables s.mem 63 (coreAMD64EvalScriptBase + word o)
        (callerRegister s.mem (q + 80#64) [(3, 32), (6, 24), (12, 16), (16, 8)]
          fun j => if j = 4 then q else s.regs j) := by
    rw [top, link, start, unwind]
    simp only [throwTables, List.findSome?_cons, row, List.lookup, dwarfRegister, ↓reduceIte]
    change unwind _ _ 63 (readLE s.mem (q + 80#64 - BitVec.ofNat 64 8) 8) _ = _
    rw [slot 8 72#64 (by decide), back]
  have second (r : Nat → Word) : unwind throwTables s.mem 63 (coreAMD64EvalScriptBase + word o) r =
      some (coreAMD64EvalScriptBase + 23547,
        fun j => if j = 4 then r 4 + BitVec.ofNat 64 0 else r j) := by
    rw [unwind]
    simp only [throwTables, List.findSome?_cons, none, found]
    congr
  refine ⟨_, first.trans (second _), ?_, ?_⟩
  · simp [callerRegister]
  · rw [calleeSaved_all]
    simp only [callerRegister, List.find?_cons, dwarfRegister, Nat.reduceEqDiff, decide_false,
      decide_true, List.find?_nil, ↓reduceIte, slot 32 48#64 (by decide),
      slot 24 56#64 (by decide), slot 16 64#64 (by decide), s3, s5, s12, r13, r14, r15, and_self]

end BtcLean.Impl.ISA.X86.Interpreter
