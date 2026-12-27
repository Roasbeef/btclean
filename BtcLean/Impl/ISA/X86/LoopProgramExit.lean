import BtcLean.Impl.ISA.X86.LoopDeepExit
import BtcLean.Impl.ISA.X86.LoopProgramGiven
import BtcLean.Impl.ISA.X86.LoopProgramNeeds
import BtcLean.Impl.ISA.X86.LoopWitnessExit

/-!
  # The script that leaves a witness program, in btcd's loop on x86-64

  The script is the output script, or it is the redeem script of a P2SH input. The loop runs
  it, and then it runs the witness script.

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
open BtcLean.Script (SigVersion)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {link prog wit : Word} {s : State}
  {d k f fee e turn pay copy i room cap : Nat} {items : List Item}
  {program : List UInt8}

/-- The free row for verifyWitnessProgram is the free row of the loop. -/
theorem rows_spare {v : WitnessTurn.View} (list : v.list = j.pl.table)
    (count : v.count = j.pl.count) (limit : v.limit = cap) : v.setup.rows = spareRows j.pl cap := by
  unfold WitnessStart.Setup.rows spareRows StackPush.slot
  change (if v.count < v.limit then [(v.list + word (24 * v.count), 24)] else []) = _
  rw [list, count, limit]

/-- From the end of the script that leaves the program to the return of the loop. -/
theorem program_exits (N : EndNeeds j lib d) (Q : ProgramNeeds j lib d k f fee e turn pay copy)
    (A : ProgramGiven j lib w i prog program wit items room cap f copy s.mem)
    (h : Ready (j.under 256) w s.mem) (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (canonical : link.toNat < 2 ^ 47) (rich : programBudget j pay copy ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: spareRows j.pl cap)
      (ProgramRule j.ctx program (items.map Item.bytes).reverse w.st.stack) s.mem) s := by
  have deep := Q.deep
  have enough : w.spare ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  unfold programBudget at rich
  have named := A.held.names
  have input := A.held.input
  have free := A.held.free
  obtain ⟨mark, before, marked⟩ := Q.place
  obtain ⟨last, small⟩ := before.last
  refine (WitnessTurn.asks N Q.check h free.extra top closed before (marked _ _ h.extra)
    input.sliced input.some.1 named canonical ⟨deep.1, by omega⟩ (by omega) run self keeps
    hold).bind fun u out => ?_
  change Served j.p lib _ u
  rcases out with ⟨no, broke⟩ | ⟨yes, v, heap, ⟨limit, names⟩, Y⟩
  · exact .done ((broke.congr (iff_of_false id fun good => no good.1)).widen fun _ => .tail _)
  have left := Y.between.spent.grown.room
  obtain ⟨list, count, index, _⟩ := Y.known
  have rows := rows_spare (j := j) list count limit
  have some : readLE s.mem (j.pl.vm + 392) 8 ≠ 0 := by
    rw [named.1]
    exact input.some.1
  have mode : j.pl.tap = 0 ∧ readLE s.mem (j.pl.vm + 392) 8 ≠ 0 ∧
      readLE s.mem (j.pl.vm + 384) 8 = 0 := ⟨N.base.2, some, named.2.2.1⟩
  have kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3 := by
    rcases before with ⟨_, two, rfl⟩ | ⟨_, three, _⟩
    · exact .inl ⟨two, marked⟩
    · exact .inr three
  by_cases few : items.length ≤ 1001
  swap
  · have D := A.deep (by omega)
    refine ((rows ▸ Y).deepens N Q.tools Q.prices (limit ▸ free) names D (by omega) deep.2
      (by omega) top canonical hold).bind fun t out => ?_
    change Served j.p lib _ t
    rcases out with ⟨none, broke⟩ | ⟨new, limit, text, room, script, rest, table, cap', rate, more,
      starts, one, price, copies, H⟩
    · rw [rows] at broke
      exact .done (broke.congr (iff_of_false id fun ⟨_, script, stack, starts, _⟩ =>
        none script stack starts))
    have cost : script.length * j.fee ≤ 10000 * j.fee := Nat.mul_le_mul_right _ starts.2.1
    have small' := D.input.small
    have size := H.stowed.size
    have dear := Nat.mul_le_mul_right rate
      (show 2 * cap' + 1 ≤ 4 * rest.length + 2007 by omega)
    refine (H.begins N.toTurnCode h (rows ▸ free.extra) D.guard (D.extra _ _ h.extra) N.rows small
      index count closed mode starts.2.2.1 (by omega) (by omega) top hold
      (spare := 2 * j.H.charge 24) (by omega)).bind fun q follows => ?_
    change Served j.p lib _ q
    have after := follows.1.grown.room
    rw [rows] at follows
    have fresh : ∀ x, Hits (table, 24 * cap') x →
        ¬j.H.live s.mem x ∨ Hits (j.pl.main, 24 * j.pl.rows) x := fun x hit => by
      rcases H.stowed.place with ⟨rfl, rfl⟩ | ⟨made, -⟩
      · rw [N.rows]
        exact .inr hit
      · obtain ⟨i, lt, rfl⟩ := hit.offset
        exact .inl (made.free i lt)
    refine (follows.exits (fun _ => Q.steps new text room script table cap' H.stowed.entry.lined
      starts.2.1) (Q.presses rate D.grows price new text room script table cap') N.toTurnCode
      Q.check kind N.version h free.extra D.guard mode top canonical le_rfl (by omega) size.1
      fresh).mono fun u L => L.congr ⟨fun clean => ⟨yes, script, _, starts, clean⟩,
        fun ⟨_, script', stack', starts', clean⟩ => ?_⟩
    obtain ⟨rfl, rfl⟩ := starts.unique starts'
    exact clean
  refine ((rows ▸ Y).starts N Q.tools Q.prices (limit ▸ free) names input few deep.2 (by omega) top
    canonical hold).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨none, broke⟩ | ⟨J, new, text, room, script, rest, starts, B⟩
  · rw [rows] at broke
    exact .done ((broke.congr (iff_of_false id fun ⟨_, script, stack, starts, _⟩ =>
      none script stack starts)).widen fun _ => .tail _)
  have price : script.length * j.fee ≤ 10000 * j.fee := Nat.mul_le_mul_right _ starts.2.1
  have few : rest.length ≤ 1000 := by
    have := starts_within starts few
    rwa [List.length_map] at this
  refine (WitnessTurn.begins N.toTurnCode B small index count few starts.2.2.1 closed
    (ver := .witnessV0) (c := j.ctx.checker) (weight := 0) (steady := j.steady)
    (fun _ => mode) (fun _ _ => id) nofun trivial (j.steady _ _ _ _ h.extra fun x mem =>
      ⟨.inl mem, B.between.steady.1 x mem⟩) top hold (spare := 2 * j.H.charge 24)
    (by rw [Job.hoard_other (by change SigVersion.witnessV0 ≠ _; decide)]; omega)).bind
      fun q ⟨spent, frame, goes⟩ => ?_
  change Served j.p lib _ q
  have left := spent.grown.room
  rw [rows] at spent goes
  obtain ⟨kept, -, -, fields⟩ := h.spread free.extra spent
  have L := goes.exits h spent frame (fun _ _ => id) (fun _ => Q.steps new text room script
    j.pl.main j.pl.rows B.entry.lined starts.2.1) N.toTurnCode Q.check kind N.version top canonical
    le_rfl (by omega) fun out one two => rules_clean h.holds.engine
      (fun x mem => (one x (.inl mem)).trans (kept x mem))
      (fun x mem => (two x mem).trans (fields x mem)) mode
  rw [show tapWords j.pl.tap .witnessV0 = [] from rfl, List.append_nil] at L
  refine L.mono fun u L =>
    ((L.widen fun _ => .tail _).congr (clean_last (segwit j.ctx) script _)).congr
      ⟨fun clean => ⟨yes, script, _, starts, clean⟩, fun ⟨_, script', stack', starts', clean⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := starts.unique starts'
  exact clean

/-- The loop runs the script that leaves the program and then the witness script. -/
theorem program_runs (K : StepNeeds j lib k) (N : EndNeeds j lib d)
    (Q : ProgramNeeds j lib d k f fee e turn pay copy)
    (A : ProgramGiven j lib w i prog program wit items room cap f copy s.mem) (h : Round j w link s)
    (inside : w.pos < j.ctx.script.length) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (rich : programBudget j pay copy ≤ w.spare) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: spareRows j.pl cap)
      (ProgramLeft j.ctx program (items.map Item.bytes).reverse
        ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  have some := rich
  unfold programBudget at some
  refine (runs_out K N.toTurnCode top (by omega) canonical inside h.approach).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (broke.over (by rw [bad]; exact id))
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  rw [← sameS] at rich
  refine (program_exits N Q (A.went ready went) ready1 top closed canonical rich run1 self
    keeps hold).mono fun u L => (L.congr ?_).back went
  rw [result]
  exact Iff.rfl

end BtcLean.Impl.ISA.X86.Loop
