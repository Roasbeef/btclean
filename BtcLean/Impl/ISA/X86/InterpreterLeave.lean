import BtcLean.Impl.ISA.X86.InterpreterEnter
import BtcLean.Impl.ISA.X86.InterpreterExit

/-!
  # EvalScript returns without a run on x86-64

  Some calls end before the loop. The payload and the alternative stack then
  have no storage, and the common exit has nothing to release. So the caller
  gets the script stack that it passed.

  Checked claims:
  * `EvalEntry.leaves`: from the common exit the call returns with the given
    verdict and status. The script stack is the one from the entry.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script (ScriptError)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs exec out : Word} {E : EvalCall} {mine : List (Word × Nat)} {k cap : Nat}
  {rows : List StackRow} {u t : State} {post : State → Prop}
  {result : Except ScriptError (List (List UInt8))}

/-- The common exit of a call that has run no opcode. -/
theorem EvalEntry.leaves (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (caller : EvalCaller p H lib S base u.mem fs E) (pc : t.pc = evalEntry + 1411)
    (tls : t.fsBase = fs) (df : t.directionFlag = false) (top : t.regs 4 = E.sp)
    (frame : t.regs 5 = E.sp + 1840#64) (total : Changes (entryRanges E exec) u.mem t.mem)
    (cells : Cells t.mem E.sp (openedCells u.regs E.err E.guard E.back))
    (first : readLE t.mem (E.sp + 288#64) 8 = 0) (stop : readLE t.mem (E.sp + 304#64) 8 = 0)
    (value : (t.regs 14).truncate 8 = (verdictWord result).truncate 8)
    (status : readLE t.mem E.err 4 = statusOf result)
    (items : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, EvalDone p H S base u.mem fs E mine k result out cap rows v →
      Served p lib post v) : Served p lib post t := by
  have room := caller.frame.room caller.ses (by decide)
  obtain ⟨stack, work, trail⟩ := entry.holds caller total
  have linked := caller.linked.work caller.ses work
  have canary := (caller.ses.canary work).trans caller.guard
  have hit (o : Word) (i : Nat) (v : Word)
      (mem : (o, i, v) ∈ openedCells u.regs E.err E.guard E.back) :
      readLE t.mem (E.sp + o) i = v := cells _ mem
  have saved := entry.saved
  rw [calleeSaved_all] at saved
  obtain ⟨g3, g5, g12, g13, g14, g15⟩ := saved
  obtain ⟨pcT, r, f, m, fsT⟩ := t
  dsimp only at *
  subst pc tls
  obtain ⟨-, t2, path2, reached⟩ := exitFree (old := 0) (room := 0) linked room top frame first
    (stop.trans (by simp [word])) (f := f) (fs := fsT)
  rw [ite_eq_left rfl] at reached
  obtain ⟨pc2, tls2, -, frame2, value2, mem2⟩ := reached
  obtain ⟨pcT, r2, f2, m2, fs2⟩ := t2
  dsimp only at *
  subst pc2 tls2 mem2
  obtain ⟨-, t3, path3, pc3, top3, kept3, tls3, mem3, value3⟩ := exitFrame (g := E.g) linked room
    frame2 caller.ses.tls canary (hit 1784#64 8 _ (by simp [openedCells]))
    (hit 1800#64 8 _ (by simp [openedCells, g3])) (hit 1808#64 8 _ (by simp [openedCells, g12]))
    (hit 1816#64 8 _ (by simp [openedCells, g13])) (hit 1824#64 8 _ (by simp [openedCells, g14]))
    (hit 1832#64 8 _ (by simp [openedCells, g15])) (hit 1840#64 8 _ (by simp [openedCells, g5]))
    (hit 1848#64 8 _ (by simp [openedCells])) caller.user (f := f2)
  have low (x : Word) : ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
    bv_decide
  have path : CheckedTrace p _ _ := path2.trans path3
  exact .code path (next t3 ⟨⟨pc3, top3, kept3, tls3, path.direction.trans df⟩,
    by rw [value3, value2, low, value], mem3.symm ▸ status, items, mem3.symm ▸ stack, entry.short,
    mem3.symm ▸ work, ⟨_, mem3.symm ▸ trail, fun _ h => h⟩⟩)

end BtcLean.Impl.ISA.X86.Interpreter
