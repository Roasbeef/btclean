import BtcLean.Impl.ISA.RV64.CoreEvalDone
import BtcLean.Impl.ISA.RV64.CoreEvalEnter
import BtcLean.Impl.ISA.RV64.CoreEvalExitCode

/-!
  # EvalScript returns without a loop on RV64

  An empty script and a script that is too long do not reach the loop. The
  function then has nothing to release. It checks the stack guard, restores
  the registers of its caller and returns.

  Checked claims:
  * `EvalEntry.leaves`: the caller gets the verdict and the status, and the
    script stack is as it was.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell exec out : Word} {E : EvalCall} {mine : List (Word × Nat)} {k cap : Nat}
  {rows : List StackRow} {u : State} {post : State → Prop} {r : Nat → Word}
  {result : Except ScriptError (List (List UInt8))}

/-- The function returns when only the prologue has run. -/
theorem EvalEntry.leaves (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (fixed : EvalCaller p H lib S base u.mem cell E)
    (total : Changes (entryRanges E exec) u.mem m)
    (cells : Cells m E.sp (openedCells u.regs E.guard))
    (first : readLE m (E.sp + 312#64) 8 = 0) (last : readLE m (E.sp + 328#64) 8 = 0)
    (r2 : r 2 = E.sp) (r3 : r 3 = E.g 3) (r4 : r 4 = E.g 4) (value : r 8 = verdictWord result)
    (status : readLE m E.err 4 = statusOf result)
    (items : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, EvalDone p H S base u.mem E mine k result out cap rows v →
      Served p lib post v) : Served p lib post ⟨evalEntry + 590, r, m⟩ := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨stack, work, trail⟩ := entry.holds fixed total
  have linked := fixed.linked.work fixed.ses work
  have seen := fixed.frame.seen fixed.ses work
  rw [fixed.guard] at seen
  obtain ⟨t, path, same, kept, reached⟩ := exitFree (old := 0) (room := 0) linked room r2
    first (last.trans (by simp [word]))
  rw [ite_eq_left rfl] at reached
  obtain ⟨pcT, q, m'⟩ := t
  dsimp only at *
  subst reached same
  have saves := entry.saved
  simp only [CoreSha.saved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at saves
  obtain ⟨-, -, g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27⟩ := saves
  obtain ⟨t, path', site, same, answer⟩ := exitFrame linked room
    ((kept 2 (by simp)).trans r2) ((kept 3 (by simp [CoreSha.saved])).trans r3)
    ((kept 4 (by simp [CoreSha.saved])).trans r4) seen (fun v mem => cells v (by
      simp only [savedCells, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp [openedCells, entry.link, g8, g9, g18, g19, g20, g21, g22, g23,
          g24, g25, g26, g27])) fixed.even
  exact .code (path.trans path') (next t ⟨site,
    answer.trans ((kept 8 (by simp [CoreSha.saved])).trans value), same.symm ▸ status, items,
    same.symm ▸ stack, entry.even, entry.short, same.symm ▸ work,
    ⟨_, same.symm ▸ trail, fun _ h => h⟩⟩)

end BtcLean.Impl.ISA.RV64.CoreEval
