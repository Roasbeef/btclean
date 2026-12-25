import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.RV64.LoopProgramExit

/-!
  # The script that leaves a witness program, in btcd's loop on RV64

  The script is the output script, or the redeem script of a P2SH input. The loop runs it,
  and then it runs the witness script.

  Checked claims:
  * From any place in that script the loop returns nil if and only if the rule accepts.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The rule after the run of the script that leaves the program. -/
def ProgramLeft (ctx : Script.Context) (program : List UInt8) (witness : List (List UInt8)) :
    Except Script.ScriptError (List (List UInt8)) → Prop
  | .ok stack => ProgramRule ctx program witness stack
  | .error _ => False

/-- The heap for the witness script and for the steps around it. -/
def programBudget (j : Job) (turn copy : Nat) : Nat :=
  10000 * j.fee + 3 * j.H.charge 24 + (3 * j.H.charge 24 + verifyPrice j.H turn copy)

variable {j : Job} {lib : Library} {w w' : Turn} {m : Memory} {link prog wit : Word}
  {program : List UInt8} {items : List Item} {S : Scripts} {s t : State} {good : Prop}
  {i room cap cost e depth fee turn copy : Nat}

/-- The exit after a stretch, as the exit of the whole. -/
theorem Over.back {ex : List (Word × Nat)}
    (h : Over j w' link (ex ++ stretchWords j w') good m t)
    (went : Went (j.under 256) w w' cost s.mem m) :
    Over j w link (ex ++ stretchWords j w) good s.mem t := by
  obtain ⟨more, spent⟩ := h.spent
  have split (v : Turn) : ex ++ stretchWords j v =
      (ex ++ (v.a.sp + word 8, 8) :: stillWords j.pl.vm) ++
        cells j.pl v.conds v.room j.ctx.sigVersion := (List.append_assoc _ _ _).symm
  rw [split] at spent
  have first : GoSpent j.H w.a.sp (stretchWords j w) cost s.mem m := loop_stretch went.spent
  refine ⟨h.pc, h.stack.trans (by rw [went.same.1]), h.thread.trans went.same.2.1, h.verdict,
    cost + more, ?_⟩
  rw [split]
  exact went.joined (first.wider (fun q one => (split w ▸ List.mem_append_right ex one :
    q ∈ (ex ++ (w.a.sp + word 8, 8) :: stillWords j.pl.vm) ++
      cells j.pl w.conds w.room j.ctx.sigVersion)) le_rfl)
    (by rw [went.same.1]; exact fun _ => id) spent

/-- The loop runs the script that leaves the program and then the witness script. -/
theorem program_runs (K : StepNeeds j lib) (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (Q : VerifyNeeds j lib e depth fee turn copy)
    (steps : ∀ arr text size script, arr.toNat % 8 = 0 → script.length ≤ 10000 →
      StepNeeds (j.witness arr text size script) lib)
    (A : ProgramAt j w i prog program wit items room cap s.mem) (h : Round j w link s)
    (inside : w.pos < j.ctx.script.length) (top : 48 ≤ w.a.top)
    (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : (j.pl.index = 1 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      (j.pl.index = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 ≠ 0))
    (rich : programBudget j turn copy ≤ w.spare) :
    Served j.p lib (Over j w link (spareRows j.pl cap ++ stretchWords j w)
      (ProgramLeft j.ctx program (items.map Item.bytes).reverse
        ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.ready
  unfold programBudget at rich
  refine (runs K N (by omega) (by omega) inside h).bind fun t out => ?_
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · refine .done ((broke.exits (good := False) id).wider
      (fun q one => List.mem_append_right _ one) ?_)
    rw [bad]
    exact Iff.rfl
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨pc1, sp1, g1, five, keeps, hold, ready1, _, cost, went⟩ := there
  dsimp only at pc1 sp1 g1 five keeps hold ready1 went
  subst pc1
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have A1 := A.went ready went
  rw [← sameA] at top sp1 keeps hold
  rw [← sameG] at g1
  refine (program_exits N C Q steps A1.input A1.fields A1.free ready1 top closed last tap
    (kind.imp id fun two => ⟨two.1, two.2 _ _ ready1.extra⟩) (by rw [sameS]; exact rich) sp1 g1
    five keeps hold).mono fun u L => ?_
  rw [result]
  exact L.back went

end BtcLean.Impl.ISA.RV64.Loop
