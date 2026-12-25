import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.CoreEvalTop

/-!
  # Errors of a handler on RV64

  A handler that fails writes the status word and jumps to the common exit
  with the result zero.

  Checked claims:
  * `Failing.next`: such a jump reaches the exit with a valid state.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n c room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {t : State} {post : State → Prop}

/-- What follows an error with the status `c`. -/
def Failing (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall) (mine : List (Word × Nat))
    (k c : Nat) : Prop :=
  ∀ v r n old room last out cap rows, EvalHold E r →
    FailedAt r E.altLast E.altFirst v.mem v →
    readLE v.mem E.err 4 = word c →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- The status word can be written. -/
theorem err_write (fixed : EvalFixed p H lib S base start cell E) :
    DataAccess p.writable E.err 4 :=
  ⟨fixed.errEven, span_part fixed.ses.write fixed.errInside fixed.ses.gap⟩

/-- The register part of a failure leads to the exit. -/
theorem Failing.next (next : Failing p H lib post S base start E mine k c)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + j) m n old room last out cap rows [])
    (hold : EvalHold E r)
    (failed : FailedAt r E.altLast E.altFirst (storeLE 4 m E.err (word c)) t)
    (small : c < 2 ^ 32) : Served p lib post t := by
  obtain ⟨pc, regs, r25, r26, r8, same⟩ := failed
  have keep : Changes [(E.err, 4)] m (storeLE 4 m E.err (word c)) := storeLE_changes
  refine next t r n old room last out cap rows hold ⟨pc, regs, r25, r26, r8, rfl⟩ ?_
    (same.symm ▸ (h.fewer.status fixed keep))
  rw [same, X86.StackReads.four]
  exact X86.Counts.low small

end BtcLean.Impl.ISA.RV64.CoreEval
