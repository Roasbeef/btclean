import BtcLean.Impl.ISA.X86.WitnessStartOutcome
import BtcLean.Impl.ISA.X86.WitnessStartTools

/-!
  # The error returns of verifyWitnessProgram on x86-64

  Checked claims:
  * `refused`: the function builds an error and returns it.
  * `declines`: the function returns the error of checkScriptParses.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Starts sent)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Fills)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main : Word}
  {depth d fee e turn cost total off next : Nat} {I : Word → Prop} {start first : Memory}
  {s : State} {v : Setup} {items : List Item} {program : List UInt8} {l : Fields}

/-- The function returned an error, and the program starts no script. -/
def Refusal (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (vm main : Word) (v : Setup) (program : List UInt8) (items : List Item)
    (cost : Nat) (first : Memory) (t : State) : Prop :=
  Runs link (sp + word 392) g t ∧
    Stage p H layout (v.writes vm main) sp g depth I start first [(384, 8, link)] cost t.mem ∧
    t.regs 0 ≠ 0 ∧ ∀ script stack, ¬Starts program (sent items) script stack

/-- This is an outcome of the function. -/
theorem Refusal.returned {t : State}
    (h : Refusal p H sp g link depth I start vm main v program items total first t)
    (le : total ≤ cost) :
    Returned p H sp g link depth I start vm main v program items cost first t :=
  ⟨h.1, h.2.1.weaken le, .inl h.2.2⟩

/-- An error return for a program that starts no script. -/
theorem refused (T : Tools p lib H d fee e turn I start)
    (fills : Fills here btcdAMD64VerifyWitnessProgram layout off next 352) (ends : Ends next)
    (even : (here + word next).toNat < 2 ^ 47) (canonical : link.toNat < 2 ^ 47)
    (deep : 8 + d ≤ depth)
    (b : Stage p H layout (v.writes vm main) sp g depth I start first l cost s.mem)
    (known : (384, 8, link) ∈ l) (run : Runs (here + word off) sp g s)
    (rich : H.charge 24 ≤ H.room s.mem) (most : cost + H.charge 24 ≤ total)
    (no : ∀ script stack, ¬Starts program (sent items) script stack) :
    Served p lib (Refusal p H sp g link depth I start vm main v program items total first) s :=
  fails T.code T.error T.image.user fills ends even canonical deep
    (b.kept.forget (l' := [(384, 8, link)]) fun q one => by rwa [List.mem_singleton.mp one])
    run (by omega) fun t run bad k =>
      .done ⟨run, (b.turn k).weaken (by omega), bad, no⟩

/-- The script does not parse. The function returns the error. -/
theorem declines
    (h : Kept p H layout sp g depth I start first [(384, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word 872) sp g s)
    (bad : s.regs 0 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 392) g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [show readLE s.mem (sp + 384#64) 8 = link from known% h 384 8 link]
  exact ⟨h.get user 376 8 (by decide), h.get user 384 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.WitnessStart
