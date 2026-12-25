import BtcLean.Impl.ISA.Spend.WitnessValid
import BtcLean.Impl.ISA.X86.InterpreterEvery
import BtcLean.Impl.ISA.X86.WitnessVerdict

/-!
  # VerifyWitnessProgram on x86-64 for every version 0 program

  Every opcode of EvalScript has a proof. So the theorem for version 0
  programs needs nothing about the opcodes of the witness script.

  Checked claims:
  * `runs_zero`: VerifyWitnessProgram has the verdict and the error of the
    reference for every version 0 program of any size and every witness,
    unless the reference stops at a number that is too long.
  * For a program of 32 bytes the witness has at most 1001 items, and its
    script has at most 10000 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (program_numbers valid_witnessScript)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Impl.ISA.X86.ScriptHash (VerifyCall VerifySpend)
open BtcLean.Script (SpendContext SpendError verifyWitnessProgram)
open BtcLean.Secp256k1 (Point)

/-- The length of the script in a P2WSH witness, which is its last item. -/
def scriptLength (witness : List (List UInt8)) : Nat := (witness.getLast?.getD []).length

/-- The storage requests that suffice for a version 0 program. Every opcode
needs at most 402 of them. -/
def requests (witness : List (List UInt8)) : Nat :=
  403 * scriptLength witness + witness.length + 118

/-- The proof covers this witness for a program of 32 bytes. -/
def InReach (witness : List (List UInt8)) : Prop :=
  witness.length ≤ 1001 ∧ scriptLength witness ≤ 10000

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache src flagsWord checker vec : Word} {R : VerifyCall} {rows : List StackRow}
  {need larger : Nat} {flags : Script.Flags} {ctx : SpendContext}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {program : List UInt8}
  {wrapped : Bool} {verdict : Except SpendError Unit}

/-- It covers the witness of a valid spend. -/
theorem InReach.valid (size : program.length = 32) {witness : List (List UInt8)}
    (few : witness.length ≤ 1001)
    (valid : verifyWitnessProgram flags ctx witness 0 program wrapped = .ok ()) :
    InReach witness := by
  refine ⟨few, ?_⟩
  rcases List.eq_nil_or_concat witness with rfl | ⟨init, code, items⟩
  · exact Nat.zero_le _
  · rw [List.concat_eq_append] at items
    have small := valid_witnessScript size items valid
    rwa [items, scriptLength, List.getLast?_append, List.getLast?_singleton]

/-- A larger bound on the storage requests is also a bound. -/
theorem runs_more
    (runs : ProgramRuns p H lib S base fs program flagsWord checker vec need verdict)
    (le : need ≤ larger) :
    ProgramRuns p H lib S base fs program flagsWord checker vec larger verdict := by
  intro C mine k u post hash flags' checker' setting entry next
  refine runs hash flags' checker' setting
    { entry with work := HeapWork.fewer (n := larger - need) ?_ } next
  rw [show k + need + (larger - need) = k + larger by omega]
  exact entry.work

/-- VerifyWitnessProgram has the verdict of the reference rule for every
version 0 program. -/
theorem runs_zero (services : Services p H lib S base encode pair)
    (main : VerifySpend p H S base R table tx cache ctx flags)
    (spend : WitnessSpend p H S base R table tx cache src rows ctx)
    (reach : program.length = 32 → InReach R.items)
    (numbers : verifyWitnessProgram flags ctx R.items 0 program wrapped ≠
      .error (.script .invalidNumber)) :
    ProgramRuns p H lib S base fs program R.flags R.checker R.witness (requests R.items)
      (verifyWitnessProgram flags ctx R.items 0 program wrapped) := by
  by_cases key : program.length = 20
  · exact runs_more (runs_keyHash services main spend key) (by unfold requests; omega)
  by_cases script : program.length = 32
  · obtain ⟨few, small⟩ := reach script
    refine runs_more (runs_scriptHash (need := 403 * scriptLength R.items) services main spend
      script few fun init code items same => ?_) (by unfold requests; omega)
    have length : scriptLength R.items = code.length := by
      rw [items, scriptLength, List.getLast?_append, List.getLast?_singleton]
      rfl
    rw [length] at small ⊢
    exact ⟨small, fun fit => runnable_all everyRuns (program_numbers script items same fit numbers)⟩
  · exact runs_more (runs_wrongSize spend key script) (Nat.zero_le _)

end BtcLean.Impl.ISA.X86.Witness
