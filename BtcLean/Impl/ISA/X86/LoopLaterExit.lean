import BtcLean.Impl.ISA.X86.LoopLeaves
import BtcLean.Impl.ISA.X86.LoopProgramNeeds
import BtcLean.Impl.ISA.X86.LoopSettled
import BtcLean.Impl.ISA.X86.LoopWhole
import BtcLean.Impl.ISA.X86.WitnessTurnAccept

/-!
  # The script that leaves a witness program of a later version, on x86-64

  The script is the output script, or it is the redeem script of a P2SH input. After it btcd
  calls verifyWitnessProgram, which returns nil for a program of a version from 1 to 16 that
  is no Taproot spend. Then the loop checks the final stack, which has only the version.

  Checked claims:
  * From any place in that script the loop returns nil if and only if the program is a true
    item.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessTurn (Precedes)
open BtcLean.Script (castToBool)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

/-- The heap for the steps after the script: the checks of the stack and the return of
verifyWitnessProgram. -/
def laterBudget (H : GoHeap) : Nat := 5 * H.charge 24

variable {j : Job} {lib : Library} {w : Turn} {link prog wit mark : Word} {s : State}
  {d k f fee e turn i n count room : Nat} {program : List UInt8} {nested : Bool}

/-- From the end of the script to the return of the loop. -/
theorem later_exits (N : EndNeeds j lib d)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (W : ∀ I m, j.extra I m → WitnessStart.Tools j.p lib j.H f fee e turn I m)
    (deep : 232 + d ≤ j.need ∧ 440 + f ≤ j.need)
    (A : LaterInput j.p j.pl.vm i prog program n wit count room w.I s.mem)
    (U : Unstarted j.ctx.flags n program nested) (small : n ≤ 16 ∧ program.length ≤ 40)
    (left : w.st.stack = [program, [UInt8.ofNat n]]) (h : Ready (j.under 256) w s.mem)
    (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (before : Precedes j.pl.index j.pl.count (if nested then 1 else 0))
    (marked : readLE s.mem (j.pl.vm + 82) 1 = if nested then 1 else 0)
    (canonical : link.toNat < 2 ^ 47) (rich : laterBudget j.H ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (Over j w link [] (castToBool program = true) s.mem) s := by
  have enough : w.spare ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  unfold laterBudget at rich
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  obtain ⟨last, few⟩ := before.last
  have limit : readLE s.mem (j.pl.vm + 144) 8 = word (readLE s.mem (j.pl.vm + 144) 8).toNat := by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have verdict : TopTrue false w.st.stack ↔ castToBool program = true := by
    rw [left]
    simp [TopTrue]
  refine (WitnessTurn.asks N C h (fun _ mem => absurd mem List.not_mem_nil) top closed before
    marked A.input A.program.1 ⟨A.fields.1, A.fields.2.1, A.fields.2.2, limit⟩ canonical
    ⟨deep.1, by omega⟩ (by omega) run self keeps hold).bind fun u out => ?_
  change Served j.p lib _ u
  rcases out with ⟨no, broke⟩ | ⟨yes, v, heap, ⟨-, names⟩, Y⟩
  · exact .done (broke.congr (iff_of_false id fun good => no (verdict.mpr good)))
  have left1 := Y.between.spent.grown.room
  have known := Y.known
  refine (Y.accepts N W names A U small marked (by rw [left]; rfl) (by omega) (by omega)).bind
    fun t R => ?_
  change Served j.p lib _ t
  refine .block (R.halts N known few hold) fun q ⟨rest, tail, H, spent⟩ => ?_
  have left2 := spent.grown.room
  have version : readLE s.mem (j.pl.vm + 384) 8 ≠ 0 := by
    rw [A.fields.2.2]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, show (0 : Word).toNat = 0 from rfl] at this
    have := U.1
    omega
  refine (H.leaves (clean := false) N.toTurnCode C top (by omega) canonical (by omega)
    fun heap one two => rules_base h.holds.engine
      (fun x mem => (one x (H.kept.2.safe x mem) (H.kept.2.off x mem)).trans (H.kept.1 x mem))
      (fun x mem => (two x mem).trans ((h.turn_kept spent).2 x mem)) N.base.2
      (.inr version)).mono fun z L => L.over.congr (iff_of_true ?_ (verdict.mp yes))
  rw [← tail, left]
  have true_ : ∀ k : Nat, k ≤ 16 → k ≠ 0 → castToBool [UInt8.ofNat k] = true := by
    decide +kernel
  simpa [TopTrue] using true_ n small.1 U.1

/-- The loop runs the script that leaves the program and returns. -/
theorem later_runs (K : StepNeeds j lib k) (N : EndNeeds j lib d)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (W : ∀ I m, j.extra I m → WitnessStart.Tools j.p lib j.H f fee e turn I m)
    (deep : 232 + d ≤ j.need ∧ 440 + f ≤ j.need)
    (A : LaterInput j.p j.pl.vm i prog program n wit count room w.I s.mem)
    (U : Unstarted j.ctx.flags n program nested) (small : n ≤ 16 ∧ program.length ≤ 40)
    (left : (run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack) =
      .ok [program, [UInt8.ofNat n]])
    (h : Round j w link s) (inside : w.pos < j.ctx.script.length) (top : 64 ≤ w.a.top)
    (before : Precedes j.pl.index j.pl.count (if nested then 1 else 0))
    (marked : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = if nested then 1 else 0)
    (canonical : link.toNat < 2 ^ 47) (rich : laterBudget j.H ≤ w.spare) :
    Served j.p lib (Over j w link [] (castToBool program = true) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  have some := rich
  unfold laterBudget at some
  refine (runs_out K N.toTurnCode top (by omega) canonical inside h.approach).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, _⟩ | ⟨w1, result, closed, there⟩
  · rw [bad] at left
    cases left
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [result] at left
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  rw [← sameS] at rich
  exact (later_exits N C W deep (A.went ready.toPrimed went) U small (Except.ok.inj left)
    ready1 top closed before (marked _ _ ready1.extra) canonical rich run1 self keeps hold).mono
      fun u L => L.back went

end BtcLean.Impl.ISA.X86.Loop
