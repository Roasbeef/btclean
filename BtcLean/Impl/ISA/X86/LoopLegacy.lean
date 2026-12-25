import BtcLean.Impl.ISA.X86.LoopWhole

/-!
  # Any input script and any output script in btcd on x86-64

  A new engine starts with an empty stack at the first script. If the input
  script is empty, it starts at the output script.

  Checked claims:
  * Execute returns nil if and only if the Script rule for spends before P2SH
    accepts the input script and the output script.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (verifyLegacy)

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {S : Scripts} {s : State} {d : Nat}

/-- The two scripts of a spend are the scripts of the engine. The engine is new,
so the stacks are empty. Execute then returns the verdict of the Script rule. -/
theorem execute_legacy {left : Nat} (two : j.pl.count = 2)
    (N : ∀ i < 2, StepNeeds (j.script S i) lib d)
    (T : TurnNeeds j lib d S) (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (some : (S 0).1 = [] → (S 1).1 ≠ [])
    (size : (S 0).1.length ≤ 10000 ∧ (S 1).1.length ≤ 10000)
    (keep : 2 * j.H.charge 24 ≤ left) (fresh : w.st = .initial [] 0 ∧ w.pos = 0)
    (top : 64 ≤ w.a.top)
    (rich : budget S j.fee (j.H.charge 24) (nextIndex S 0 2 + 1) 2 + left ≤ w.spare)
    (h : Called (j.script S (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) :
    Served j.p lib (Returned j w link
      (verifyLegacy j.ctx.flags j.ctx.checker (S 0).1 (S 1).1 = .ok ()) s) s := by
  have solid : ∀ i, i + 1 < 2 → (S i).1 = [] → (S (i + 1)).1 ≠ [] := by
    intro i lt
    obtain rfl : i = 0 := by omega
    exact some
  have lt : nextIndex S 0 2 < 2 := by
    unfold nextIndex
    split <;> decide
  have inside : w.pos < (S (nextIndex S 0 2)).1.length := by
    rw [fresh.2]
    exact List.length_pos_iff.mpr (next_solid solid lt)
  have done := execute_scripts (i := nextIndex S 0 2) (by rw [two]; exact N) T C own mark
    (by rw [two]; exact solid) keep (by rw [two]; exact lt) inside top (by rw [two]; exact rich)
    h plain
  have same : restResult j S (nextIndex S 0 2) w = evalList j.ctx [(S 0).1, (S 1).1] [] := by
    have start : restResult j S (nextIndex S 0 2) w =
        evalList j.ctx (scriptsFrom S (nextIndex S 0 2) 2) [] := by
      unfold restResult
      rw [fresh.1, fresh.2, two, scripts_cons lt, evalList]
      rfl
    rw [start, evalList_next]
    rfl
  obtain ⟨⟨flags, version, checker, script⟩, base⟩ : ∃ c, j.ctx = c := ⟨_, rfl⟩
  obtain rfl : version = .base := by
    have := T.base.1
    rwa [base] at this
  rw [same, base, accepted_legacy size.1 size.2] at done
  rw [base]
  exact done

end BtcLean.Impl.ISA.X86.Loop
