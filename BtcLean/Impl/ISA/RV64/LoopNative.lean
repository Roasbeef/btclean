import BtcLean.Impl.ISA.LoopProgramPush
import BtcLean.Impl.ISA.RV64.LoopCaller
import BtcLean.Impl.ISA.RV64.LoopProgramRun
import BtcLean.Impl.ISA.RV64.LoopScripts
import BtcLean.Impl.ISA.RV64.LoopWhole

/-!
  # Execute for an output with a version-zero witness program on RV64

  The input script is empty, so the engine starts at the output script.

  Checked claims:
  * Execute returns nil if and only if the program is true as a stack item, it fits the
    witness, and the witness script leaves exactly one item, which is true.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (witnessProgram?)
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link prog wit : Word}
  {program : List UInt8} {items : List Item} {S : Scripts} {s : State}
  {i room e depth fee turn copy : Nat}

/-- A full list of scripts has no free row. -/
theorem spareRows_full {pl : Place} (two : pl.count = 2) : spareRows pl 2 = [] :=
  ite_eq_right (by omega)

/-- Stores to the stack area keep the facts on the witness program. -/
theorem _root_.BtcLean.Impl.ISA.Loop.ProgramAt.off {need : Nat}
    (A : ProgramAt j w i prog program wit items room 2 m) (two : j.pl.count = 2)
    (h : Ready (j.under need) w m) (away : ∀ x, w.a.Off x → heap x = m x) :
    ProgramAt j w i prog program wit items room 2 heap := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have still (q : Word × Nat) (mem : q ∈ stillWords j.pl.vm) := area_still h.holds away q mem
  have last (off : Nat) (inner : off + 8 ≤ 48) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part (still (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _))))
      (e.read.field 384 48 (by decide)).1 inner
  have first := read_part (still (j.pl.vm + 128, 40) (.head _))
    (e.read.field 128 40 (by decide)).1 (off := 16) (k := 8) (by decide)
  rw [BitVec.add_assoc] at first
  exact {
    input := A.input.steady fun x mem => ⟨mem, away x (h.frame.off x mem)⟩
    fields := ⟨(last 8 (by decide)).trans A.fields.1, (last 16 (by decide)).trans A.fields.2.1,
      (last 0 (by decide)).trans A.fields.2.2⟩
    free := {
      header := first.trans A.free.header
      table := A.free.table
      records := A.free.records
      space := A.free.space
      extra := by rw [spareRows_full two]; exact .none } }

/-- Execute runs the output script and the witness script and returns the verdict of the
rule. -/
theorem execute_native (two : j.pl.count = 2) (first : j.pl.index ≤ 1)
    (N : StepNeeds (Job.at_ j S 1) lib) (T : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (Q : VerifyNeeds j lib e depth fee turn copy)
    (steps : ∀ arr text size script, arr.toNat % 8 = 0 → script.length ≤ 10000 →
      StepNeeds ((Job.at_ j S 1).witness arr text size script) lib)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) (tap : j.pl.tap = 0)
    (found : witnessProgram? (S 1).1 = some (0, program))
    (A : ProgramAt (Job.at_ j S 1) w i prog program wit items room 2 s.mem)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 48 ≤ w.a.top)
    (rich : programBudget j turn copy ≤ w.spare) (h : Called (Job.at_ j S 1) w link s) :
    Served j.p lib (Returned j w link
      (ProgramRule j.ctx program (items.map Item.bytes).reverse [program, []]) s) s := by
  refine Served.block (h.starts own T.loop T.version top) fun u ⟨round, writes, saved⟩ => ?_
  have ready := h.ready
  have away : ∀ x, w.a.Off x → u.mem x = s.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ready.frame.held.off_base off (by omega)
  have inside : w.pos < (S 1).1.length := by
    rw [fresh.2, (program_shape found).1]
    exact Nat.succ_pos _
  refine (program_runs (j := Job.at_ j S 1) N (T.at_ first) C
    ⟨Q.code, Q.deep, Q.cached, Q.turns, Q.copies⟩ steps (A.off two ready away) round inside top
    two tap (.inl ⟨rfl, mark⟩) rich).bind fun t L => ?_
  rw [spareRows_full (pl := (Job.at_ j S 1).pl) two, List.nil_append] at L
  refine Served.block (returns (j := Job.at_ j S 1) own ready top writes round.ready saved L.pc
    L.stack L.thread L.verdict L.spent) fun _ done => .done
      ⟨done.pc, done.stack, done.thread, done.verdict.trans ?_, done.spent⟩
  have left := evalList_program (ctx := j.ctx) (stack := []) found (by decide)
  rw [fresh.1, fresh.2]
  change ProgramLeft (Job.at_ j S 1).ctx program _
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

end BtcLean.Impl.ISA.RV64.Loop
