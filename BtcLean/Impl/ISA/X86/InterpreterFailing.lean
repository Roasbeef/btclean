import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterTop

/-!
  # Errors of a handler on x86-64

  A handler that fails writes the status word and jumps to the common exit
  with the result zero.

  Checked claims:
  * `Failing.next`: such a jump reaches the exit with a valid state.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n c room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {t : State} {post : State → Prop}

/-- What follows an error with the status `c`. -/
def Failing (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k c : Nat) : Prop :=
  ∀ v n old room last out cap rows, EvalSite fs E (evalEntry + 1344) v →
    v.regs 13 = E.altLast → v.regs 15 = E.altFirst → (v.regs 14).truncate 8 = 0#8 →
    readLE v.mem E.err 4 = word c →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- The status word can be written. -/
theorem err_write (fixed : EvalFixed p H lib S base start fs E) : UserSpan p.writable E.err 4 :=
  span_part fixed.ses.write fixed.errInside (by decide : 4 < 2 ^ 47)

/-- The register part of a failure leads to the exit. -/
theorem Failing.next (next : Failing p H lib post S base start fs E mine k c)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + j) m n old room last out cap rows [])
    (failed : FailedAt fs E.sp E.script E.altLast E.altFirst (storeLE 4 m E.err (word c)) t)
    (df : t.directionFlag = false) (small : c < 2 ^ 32) : Served p lib post t := by
  obtain ⟨pc, tls, top, frame, script, r13, r15, r14, same⟩ := failed
  have keep : Changes [(E.err, 4)] m (storeLE 4 m E.err (word c)) := storeLE_changes
  refine next t n old room last out cap rows ⟨pc, top, frame, script, tls, df⟩ r13 r15 r14 ?_
    (same.symm ▸ (h.fewer.status fixed keep))
  rw [same, StackReads.four]
  exact Counts.low small

end BtcLean.Impl.ISA.X86.Interpreter
