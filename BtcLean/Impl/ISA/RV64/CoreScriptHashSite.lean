import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreScriptHashCallData

/-!
  # The registers of VerifyScript between two steps on RV64

  Callee-saved registers hold the arguments. Every step has to keep them.

  Checked claims:
  * Steps that keep these registers keep the arguments.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word State)
open CoreEval (Regs)
open CoreSha (saved)
open CoreSpend (CallSite)

/-- VerifyScript is at the instruction `pc`, and the registers hold the
values `vals`. -/
structure VerifySite (vals : List (Nat × Word)) (pc : Word) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The registers. -/
  regs : Regs vals v.regs

variable {vals more : List (Nat × Word)} {r t g : Nat → Word} {R : VerifyCall}
  {pc : Word} {u : State}

/-- The values stay if the registers do. -/
theorem keepRegs (h : Regs vals r) (same : ∀ v ∈ vals, t v.1 = r v.1) : Regs vals t :=
  fun v mem => (same v mem).trans (h v mem)

/-- Two lists of registers. -/
theorem joinRegs (h : Regs vals r) (g : Regs more r) : Regs (vals ++ more) r :=
  fun v mem => (List.mem_append.mp mem).elim (h v) (g v)

/-- The first part of a list. -/
theorem headRegs (h : Regs (vals ++ more) r) : Regs vals r :=
  fun v mem => h v (List.mem_append_left _ mem)

/-- A callee keeps the values. -/
theorem backRegs (h : Regs vals g) (site : CallSite R.sp g pc u)
    (own : ∀ v ∈ vals, v.1 ∈ saved ∨ v = (2, R.sp)) : Regs vals u.regs := by
  intro v mem
  rcases own v mem with in_ | rfl
  · exact (site.kept _ in_).trans (h v mem)
  · exact site.top

/-- The registers of the body are kept by every callee. -/
theorem mainOwn : ∀ v ∈ R.main, v.1 ∈ saved ∨ v = (2, R.sp) := by
  simp [VerifyCall.main, VerifyCall.early, VerifyCall.held, VerifyCall.live, saved]

/-- The registers of the prologue one by one. -/
theorem earlyRegs (h : Regs R.early r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧ r 4 = R.g 4 ∧ r 24 = R.cell ∧
    r 8 = R.err ∧ r 18 = R.witness ∧ r 19 = R.sig ∧ r 20 = R.checker ∧ r 9 = R.flags ∧
    r 23 = R.lock := by
  simpa [Regs, VerifyCall.early, VerifyCall.held, VerifyCall.live] using h

/-- So do all of them. -/
theorem mainRegs (h : Regs R.main r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧ r 4 = R.g 4 ∧ r 24 = R.cell ∧
    r 8 = R.err ∧ r 18 = R.witness ∧ r 19 = R.sig ∧ r 20 = R.checker ∧ r 9 = R.flags ∧
    r 23 = R.lock ∧ r 26 = R.sp + 56#64 := by
  simpa [Regs, VerifyCall.main, VerifyCall.early, VerifyCall.held, VerifyCall.live] using h

/-- Show that a step keeps the listed registers. -/
macro (name := rvKept) "rv_kept" : tactic => `(tactic|
  simp [VerifyCall.main, VerifyCall.early, VerifyCall.held, VerifyCall.live,
    Btcd.RiscV.put_apply])

end BtcLean.Impl.ISA.RV64.CoreScriptHash
