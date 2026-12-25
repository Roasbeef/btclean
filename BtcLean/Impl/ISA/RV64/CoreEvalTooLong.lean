import BtcLean.Impl.ISA.RV64.CoreEvalLeave

/-!
  # EvalScript refuses a script that is too long on RV64

  A script for the first two signature versions may have at most 10000
  bytes. EvalScript looks at the length before it reads the first opcode.

  Checked claims:
  * The call fails with the status for the script size and leaves the script
    stack as it is.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell exec out : Word} {E : EvalCall} {mine : List (Word × Nat)} {k cap : Nat}
  {rows : List StackRow} {u : State} {post : State → Prop}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- EvalScript does not run a script of more than 10000 bytes. -/
theorem evalTooLong (fixed : EvalCaller p H lib S base u.mem cell E)
    (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (services : Services p H lib S base encode pair) (old : E.version ≠ 3#64)
    (long : 10000 < E.code.length)
    (next : ∀ v, EvalDone p H S base u.mem E mine k (.error .scriptSize) out cap rows v →
      Served p lib post v) : Served p lib post u := by
  refine entry.stores fixed services fun t size pc regs r15 bound limit total cells => ?_
  have linked := fixed.linked.work fixed.ses (entry.holds fixed total).2.1
  obtain ⟨r2, r3, r4, -, -, r19, -, r22, -⟩ := regs
  obtain ⟨pcT, r, m⟩ := t
  dsimp only at *
  subst pc
  have version : E.version = 0 ∨ E.version = 1 := entry.versions.imp_right fun h =>
    h.resolve_right old
  obtain ⟨t, path, pc, kept, r8, keep, start, stop, status⟩ := enterTooLong (exec := exec)
    linked (fixed.frame.room fixed.ses) r2 r19 fixed.errSome r22 version r15
    (by omega) bound (cells (48#64, 8, E.data) (by simp))
    ⟨fixed.errEven, span_part fixed.ses.write fixed.errInside fixed.ses.gap⟩
    fixed.errApart.symm.reads
  obtain ⟨pcT, r', m'⟩ := t
  dsimp only at *
  subst pc
  exact .code path (entry.leaves (result := .error .scriptSize) fixed
    (total.trans (keep.parts statusParts))
    (fun v mem => cells.changes keep (entry.statusAway fixed) v (List.mem_append_left _ mem))
    start stop ((kept 2 (by simp)).trans r2)
    ((kept 3 (by simp)).trans r3) ((kept 4 (by simp)).trans r4) r8 status
    (fun _ eq => by cases eq) next)

end BtcLean.Impl.ISA.RV64.CoreEval
