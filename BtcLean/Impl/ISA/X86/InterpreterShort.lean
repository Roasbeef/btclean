import BtcLean.Impl.ISA.X86.InterpreterFailing
import BtcLean.Impl.ISA.X86.InterpreterShortCode
import BtcLean.Impl.ISA.X86.InterpreterRows

/-!
  # Opcodes on a stack that is too short

  Every counted opcode first compares the length of the stack with the number
  of its operands. The error exits write status 17.

  Checked claims:
  * OP_DUP and OP_HASH160 fail on an empty stack.
  * OP_EQUAL, OP_EQUALVERIFY and OP_CHECKSIG fail on fewer than two elements.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k j n o room cap : Nat} {last : List UInt8} {rows : List StackRow} {u : State}
  {post : State → Prop}

/-- A stack has at most one element or two at its top. -/
theorem two_rows (rows : List StackRow) :
    rows.length ≤ 1 ∨ ∃ front second row, rows = front ++ [second] ++ [row] := by
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · exact .inl (by simp)
  rcases List.eq_nil_or_concat' front with rfl | ⟨front, second, rfl⟩
  · exact .inl (by simp)
  · exact .inr ⟨front, second, row, rfl⟩

/-- One operand is missing. -/
theorem missingOne (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + j) u.mem n old room last out cap [] [])
    (place : o ∈ [2564, 6656]) (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 o) u)
    (next : Failing p H lib post S base start fs E mine k 17) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have read := span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have write := err_write fixed
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, failed⟩ := shortOne linked room' o place top frame
    (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) read h.stack.first
    (h.stack.last.trans (by simp)) (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
    (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome write (f := f)
    (fs := fsV)
  exact .code path (next.next fixed h (script ▸ failed) (path.direction.trans df) (by decide))

/-- At least one of two operands is missing. -/
theorem missingTwo (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + j) u.mem n old room last out cap rows [])
    (few : rows.length ≤ 1) (place : o ∈ [3342, 3420])
    (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 o) u)
    (next : Failing p H lib post S base start fs E mine k 17) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have read := span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have write := err_write fixed
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, keep, failed⟩ := shortTwo linked room' o place top frame
    (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) read h.stack.first
    h.stack.last few (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
    (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome write (f := f)
    (fs := fsV)
  exact .code path (next.next fixed (h.changes fixed keep (by decide) (by decide))
    (script ▸ failed) (path.direction.trans df) (by decide))

end BtcLean.Impl.ISA.X86.Interpreter
