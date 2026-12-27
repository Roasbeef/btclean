import BtcLean.Impl.ISA.RV64.LeafModelNeeds
import BtcLean.Impl.ISA.RV64.LoopRounds

/-!
  # The example runs its leaf script on RV64

  Checked claims:
  * From the first opcode of the leaf script the loop returns an error, and then
    the Script rule fails, or it reaches the end of the script with the state of
    the rule.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (RunStep run)

variable {P : Path} {spend : SpendContext} {spare : Nat}

/-- The registers at the first call of Step for the leaf script. -/
def leafRegs (j : Nat) : Word :=
  if j = 1 then btcdRV64ExecuteLoopBase + word 40 else if j = 2 then old
  else if j = 10 then spot 0 else if j = 27 then thread else 0

/-- The machine at the first call of Step for the leaf script. -/
def Path.state (P : Path) : State := ⟨btcdRV64EngineStepBase, leafRegs, P.memory⟩

/-- What the callers of the opcodes keep of the stack adds up to the whole. -/
private theorem core_back {j : Job} (deep : 176 ≤ j.need) : (j.core.under 104).under 72 = j := by
  unfold Job.core Job.under
  dsimp only
  rw [show j.need - 176 + 104 + 72 = j.need by omega]

/-- The premises of Step for the leaf script. -/
theorem leaf_steps (l : P.Fits) (s : P.Spends spend) :
    StepNeeds (P.job spend fee 0x2000) (library arena) := by
  have N := leaf_opcodes l s
  have runs := execute_every (leaf_obligations l s)
    fun I m extra => (N.image I m extra).texts _ (by in_image)
  rw [core_back (by change 176 ≤ 0x2000; decide)] at runs
  exact {
    code := fun I m extra => LoopImage.step (G := idle (P.job spend fee 0x2000) I m)
      (N.image I m extra)
    box := fun v m extra => LoopImage.box (G := ground (P.job spend fee 0x2000) v m)
      (N.image _ _ extra) (loop_library (depth := 0x1000))
    runs := runs
    deep := by change 104 ≤ 0x2000; decide
    few := (by decide : 3 < 2 ^ 63) }

/-- The loop calls Step for the first opcode of the leaf script. -/
theorem leaf_round (l : P.Fits) (parses : Spend.Parses P.script)
    (rich : P.script.length * fee + spare ≤ 8 * (7 * 2 ^ 49 - 2 ^ 23 - 6088)) :
    Round (P.job spend fee 0x2000) (P.dawn 0x3000 spare) P.link P.state where
  pc := rfl
  back := rfl
  stack := rfl
  thread := rfl
  self := rfl
  ready := leaf_ready (need := 0x2000 + 256) l parses (by decide) (by decide) rich
  kept := by
    constructor
    · exact (leaf_piece l (a := old) (n := 8) (v := P.link) (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) le_rfl).trans
          BitVec.and_allOnes
    exact (leaf_piece l (a := old + 32) (n := 8) (v := spot 0) (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) le_rfl).trans
        BitVec.and_allOnes

/-- The loop runs the leaf script of the example as the Script rule does. -/
theorem leaf_runs (l : P.Fits) (s : P.Spends spend) (parses : Spend.Parses P.script)
    (some : P.script ≠ []) :
    let j := P.job spend fee 0x2000
    let w := P.dawn 0x3000 24
    Served permissions (library arena) (fun t =>
      (∃ e, run j.ctx P.script w.st = .error e ∧ Broke j w P.link P.state t) ∨
      ∃ w', Relation.ReflTransGen (RunStep j.ctx) (P.script, w.st) ([], w'.st) ∧
        Reached j w w' P.link P.state t) P.state :=
  have N := leaf_opcodes l s
  have rich : P.script.length * fee + 24 ≤ 8 * (7 * 2 ^ 49 - 2 ^ 23 - 6088) := by
    have := l.script
    unfold fee
    omega
  have enough : arena.strict.charge 24 ≤ 24 := by decide
  have start := leaf_round l parses rich (spend := spend)
  rounds (w := P.dawn 0x3000 24) (leaf_steps l s)
    (fun I m extra => (N.image I m extra).texts _ (by in_image))
    (by decide : 40 ≤ 136) enough (List.length_pos_iff.mpr some) start.call fun t _ _ =>
      .of_small t.opcode start.ready.holds.engine.wide.1 start.ready.small

end BtcLean.Impl.ISA.RV64.Model
