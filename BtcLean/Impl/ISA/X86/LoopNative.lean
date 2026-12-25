import BtcLean.Impl.ISA.LoopProgramArea
import BtcLean.Impl.ISA.LoopProgramPush
import BtcLean.Impl.ISA.X86.LoopProgramExit
import BtcLean.Impl.ISA.X86.LoopScripts

/-!
  # Execute for an output with a version-zero witness program on x86-64

  The input script is empty, so the engine starts at the output script.

  Checked claims:
  * Execute returns nil if and only if the program is true as a stack item, it fits the
    witness, and the witness script leaves exactly one item, which is true.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (witnessProgram?)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {link prog wit : Word} {s : State}
  {d k f fee e turn pay copy i room : Nat} {S : Scripts} {items : List Item}
  {program : List UInt8}

/-- Execute runs the output script and the witness script and returns the verdict of the
rule. -/
theorem execute_native (two : j.pl.count = 2) (K : StepNeeds (j.script S 1) lib k)
    (N : TurnNeeds j lib d S) (Q : ProgramNeeds (j.script S 1) lib d k f fee e turn pay copy)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (found : witnessProgram? (S 1).1 = some (0, program))
    (A : ProgramGiven (j.script S 1) lib w i prog program wit items room 2 f copy s.mem)
    (extra : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : programBudget j pay copy ≤ w.spare) (h : Called (j.script S 1) w link s) :
    Served j.p lib (Returned j w link
      (ProgramRule j.ctx program (items.map Item.bytes).reverse [program, []]) s) s := by
  have first := h.ready
  have inside : w.pos < (S 1).1.length := by
    rw [fresh.2, (program_shape found).1]
    exact Nat.succ_pos _
  refine (execute_over (j := j.script S 1) (N.script 1).toTurnCode own N.version top h
    (spared_header (j := j.script S 1) extra) fun u round away =>
      (program_runs K (N.script 1).toEndNeeds Q (A.off two first away) round inside top (by decide)
        rich).mono fun t L => (spareRows_full (pl := (j.script S 1).pl) two ▸ L).congr ?_).mono
      fun t done => ⟨done.run, done.verdict, done.spent⟩
  have left := evalList_program (ctx := j.ctx) (stack := []) found (by decide)
  rw [fresh.1, fresh.2]
  change ProgramLeft (j.script S 1).ctx program _
    ((run { j.ctx with script := (S 1).1 } (S 1).1 (.initial [] 0)).map (·.stack)) ↔ _
  rw [evalList] at left
  cases result : run { j.ctx with script := (S 1).1 } (S 1).1 (.initial [] 0) with
  | error e => rw [result] at left; cases left
  | ok st =>
    rw [result] at left
    have eq : st.stack = [program, []] := Except.ok.inj left
    change ProgramRule _ program _ st.stack ↔ _
    rw [eq]
    exact Iff.rfl

end BtcLean.Impl.ISA.X86.Loop
