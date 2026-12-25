import BtcLean.Impl.ISA.RV64.CoreThrowLibrary
import BtcLean.Impl.ISA.RV64.CoreThrowNumberCode

/-!
  # The way of the error for a number that is too long on RV64

  The exception starts in the constructor of `CScriptNum`. The search passes
  this frame and ends in EvalScript.

  Checked claims:
  * `caught_number`: from each of the twelve calls, control continues at
    offset 16880 of EvalScript with the stack pointer and the registers of
    that call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open X86 (Slots)

variable {q : Word} {g : Nat → Word} {s : State} {o : Nat}

/-- The return address behind a call of EvalScript, as a number. -/
private theorem call_place : ∀ o ∈ numberCalls,
    (coreRV64EvalScriptBase + word o).toNat = coreRV64EvalScriptBase.toNat + o := by
  decide

/-- The search ends in EvalScript. -/
theorem caught_number (mem : o ∈ numberCalls) (top : s.regs 2 = q)
    (link : s.regs 1 = coreRV64ReadNumberBase + 268)
    (saves : Slots s.mem q (throwSaved g (coreRV64EvalScriptBase + word o)))
    (held : ∀ j ∈ numberHeld, s.regs j = g j) :
    ∃ there, caughtAt s = some (coreRV64EvalScriptBase + 16880, there) ∧
      there 2 = q + 80#64 ∧ ∀ j ∈ saved, there j = g j := by
  simp only [Slots, throwSaved, List.forall_mem_cons] at saves
  obtain ⟨s18, s9, s8, back, -⟩ := saves
  have row : numberTables.row (coreRV64ReadNumberBase + 268).toNat = _ := numberRow
  have none : numberTables.row (coreRV64EvalScriptBase + word o).toNat = none :=
    (call_place o mem).symm ▸ numberRow_none o mem
  have found := (call_place o mem).symm ▸ evalRow o mem
  have slot (a : Nat) (b : Word) (eq : 80#64 - BitVec.ofNat 64 a = b) :
      q + 80#64 - BitVec.ofNat 64 a = q + b := by
    rw [← eq, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have first : unwind throwTables s.mem 64 (s.regs 1) s.regs =
      unwind throwTables s.mem 63 (coreRV64EvalScriptBase + word o)
        (callerRegister s.mem (q + 80#64) [(18, 32), (9, 24), (8, 16), (1, 8)] s.regs) := by
    rw [link, unwind]
    simp only [throwTables, List.findSome?_cons, row, List.lookup, top]
    change unwind _ _ 63 (readLE s.mem (q + 80#64 - BitVec.ofNat 64 8) 8) _ = _
    rw [slot 8 72#64 (by decide), back]
  have second (r : Nat → Word) : unwind throwTables s.mem 63 (coreRV64EvalScriptBase + word o) r =
      some (coreRV64EvalScriptBase + 16880,
        fun j => if j = 2 then r 2 + BitVec.ofNat 64 0 else r j) := by
    rw [unwind]
    simp only [throwTables, List.findSome?_cons, none, found]
    congr
  refine ⟨_, first.trans (second _), ?_, ?_⟩
  · simp [callerRegister]
  · simp only [numberHeld, List.forall_mem_cons] at held
    simp [saved, callerRegister, List.lookup, slot 32 48#64 (by decide), slot 24 56#64 (by decide),
      slot 16 64#64 (by decide), s18, s9, s8, held]

end BtcLean.Impl.ISA.RV64.CoreEval
