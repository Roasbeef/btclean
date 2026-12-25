import BtcLean.Impl.ISA.X86.LoopProgramNeeds
import BtcLean.Impl.ISA.X86.LoopWitnessExit

/-!
  # The script that leaves a witness program, in btcd's loop on x86-64

  The script is the output script of an input that is not a P2SH input. The loop runs it, and
  then it runs the witness script.

  Checked claims:
  * From any place in that script the loop returns nil if and only if the rule accepts.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessStart (startCost)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {link prog wit : Word} {s : State}
  {d k f fee e turn pay copy i room : Nat} {S : Scripts} {items : List Item}
  {program : List UInt8}

/-- From the end of the script that leaves the program to the return of the loop. -/
theorem program_exits (N : TurnNeeds j lib d S) (Q : ProgramNeeds j lib d k f fee e turn pay copy)
    (A : ProgramAt j w i prog program wit items room 2 s.mem) (h : Ready (j.under 256) w s.mem)
    (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (second : j.pl.index = 1 ∧ j.pl.count = 2) (canonical : link.toNat < 2 ^ 47)
    (rich : programBudget j pay copy ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (Over j w link
      (ProgramRule j.ctx program (items.map Item.bytes).reverse w.st.stack) s.mem) s := by
  have deep := Q.deep
  have enough : w.spare ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  unfold programBudget at rich
  have named := A.names
  refine (WitnessTurn.asks N Q.check h top closed second (Q.mark _ _ h.extra) A.input named
    canonical ⟨deep.1, by omega⟩ (by omega) run self keeps hold).bind fun u out => ?_
  change Served j.p lib _ u
  rcases out with ⟨no, broke⟩ | ⟨yes, v, heap, names, Y⟩
  · exact .done (broke.over fun good => no good.1)
  have left := Y.between.spent.grown.room
  refine (Y.starts N Q.tools Q.prices rfl second.2 names.1 names.2 A.input deep.2 (by omega) top
    canonical hold).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨none, broke⟩ | ⟨J, new, text, room, script, rest, starts, B⟩
  · exact .done (broke.over fun ⟨_, script, stack, starts, _⟩ => none script stack starts)
  have some : readLE s.mem (j.pl.vm + 392) 8 ≠ 0 := by
    rw [named.1]
    exact A.input.some.1
  have mode : j.pl.tap = 0 ∧ readLE s.mem (j.pl.vm + 392) 8 ≠ 0 ∧
      readLE s.mem (j.pl.vm + 384) 8 = 0 := ⟨N.base.2, some, named.2.2.1⟩
  have price : script.length * j.fee ≤ 10000 * j.fee := Nat.mul_le_mul_right _ starts.2.1
  have few : rest.length ≤ 1000 := by
    have := starts.few
    have := A.input.few
    simp only [List.length_map, sent, List.length_reverse] at *
    omega
  refine (WitnessTurn.begins N B second.2 Y.known.2.2.1 few starts.2.2.1 closed mode top hold
    (spare := 2 * j.H.charge 24) (by omega)).bind fun q ⟨spent, goes⟩ => ?_
  change Served j.p lib _ q
  have last := spent.grown.room
  refine (goes.exits h spent (fun _ => Q.steps new text room script B.started.entry.lined
    starts.2.1) N.toTurnCode Q.check second.2 Q.mark N.version top canonical le_rfl (by omega)
    mode).mono fun u L => L.congr
      ⟨fun clean => ⟨yes, script, _, starts, clean⟩, fun ⟨_, script', stack', starts', clean⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := starts.unique starts'
  exact clean

/-- The loop runs the script that leaves the program and then the witness script. -/
theorem program_runs (K : StepNeeds j lib k) (N : TurnNeeds j lib d S)
    (Q : ProgramNeeds j lib d k f fee e turn pay copy)
    (A : ProgramAt j w i prog program wit items room 2 s.mem) (h : Round j w link s)
    (inside : w.pos < j.ctx.script.length) (top : 64 ≤ w.a.top)
    (second : j.pl.index = 1 ∧ j.pl.count = 2) (canonical : link.toNat < 2 ^ 47)
    (rich : programBudget j pay copy ≤ w.spare) :
    Served j.p lib (Over j w link
      (ProgramLeft j.ctx program (items.map Item.bytes).reverse
        ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  have some := rich
  unfold programBudget at some
  refine (runs_out K N.toTurnCode top (by omega) canonical inside h).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (broke.over (by rw [bad]; exact id))
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  rw [← sameS] at rich
  refine (program_exits N Q (A.went ready went) ready1 top closed second canonical rich run1 self
    keeps hold).mono fun u L => (L.congr ?_).back went
  rw [result]
  exact Iff.rfl

end BtcLean.Impl.ISA.X86.Loop
