import BtcLean.Impl.ISA.RV64.LoopLaterExit
import BtcLean.Impl.ISA.RV64.LoopProgramRun

/-!
  # The script that leaves a witness program of a later version, on RV64

  The script is the output script, or the redeem script of a P2SH input.

  Checked claims:
  * From any place in that script the loop returns nil if and only if the program is a true
    item.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.RV64.WitnessStart (AcceptCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {link prog wit : Word} {program : List UInt8}
  {S : Scripts} {s : State} {i n count room : Nat} {nested : Bool}

/-- The loop runs the script that leaves the program and returns. -/
theorem later_runs (K : StepNeeds j lib) (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (L : ∀ v m, j.extra v.I m → AcceptCode (ground j v m) lib) (deep : 424 ≤ j.need)
    (A : LaterInput j.p j.pl.vm i prog program n wit count room w.I s.mem)
    (U : Unstarted j.ctx.flags n program nested) (small : n ≤ 16 ∧ program.length ≤ 40)
    (left : (run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack) =
      .ok [program, [UInt8.ofNat n]])
    (h : Round j w link s) (inside : w.pos < j.ctx.script.length) (top : 48 ≤ w.a.top)
    (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : (j.pl.index = 1 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      (j.pl.index = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 ≠ 0))
    (mark : nested = true → j.pl.index = 2) (rich : laterBudget j.H ≤ w.spare) :
    Served j.p lib (Over j w link (stretchWords j w) (Script.castToBool program = true) s.mem)
      s := by
  have ready : Ready (j.under 256) w s.mem := h.ready
  refine (runs K N (by omega) (by unfold laterBudget at rich; omega) inside h).bind fun t out => ?_
  rcases out with ⟨e, bad, _⟩ | ⟨w1, result, closed, there⟩
  · rw [bad] at left
    cases left
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨pc1, sp1, g1, five, keeps, hold, ready1, _, cost, went⟩ := there
  dsimp only at pc1 sp1 g1 five keeps hold ready1 went
  subst pc1
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [result] at left
  rw [← sameA] at top sp1 keeps hold
  rw [← sameG] at g1
  refine (later_exits N C L deep (A.went ready.toPrimed went) U small (Except.ok.inj left) ready1
    top closed
    last tap (kind.imp (fun one => ⟨one.1, one.2 _ _ ready1.extra⟩)
      fun two => ⟨two.1, two.2 _ _ ready1.extra⟩) mark (by rw [sameS]; exact rich) sp1 g1 five keeps
    hold).mono fun u L => ?_
  exact Over.back (ex := []) (L.wider (fun q one => turn_stretch one) Iff.rfl) went

end BtcLean.Impl.ISA.RV64.Loop
