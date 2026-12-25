import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreEvalShortCode

/-!
  # Too few elements for a handler on RV64

  A handler that needs one or two elements stops with the reference error
  for a stack that is too small.

  Checked claims:
  * `missingOne`: DUP and HASH160 fail on the empty stack.
  * `missingTwo`: the comparisons and CHECKSIG fail on a stack with fewer
    than two elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k j n o room cap : Nat} {last : List UInt8} {rows : List StackRow} {u : State}
  {post : State → Prop}

/-- One operand is missing. -/
theorem missingOne (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + j) u.mem n old room last out cap [] [])
    (place : o ∈ [1630, 4600]) (site : EvalSite E (evalEntry + BitVec.ofNat 64 o) u)
    (next : Failing p H lib post S base start E mine k 17) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have all := hold.all
  obtain ⟨t, path, failed⟩ := shortOne linked room' o place all.1 all.2.2.2.1 all.2.2.2.2.2.1 read
    fixed.vecEven h.stack.first (h.stack.last.trans (by simp))
    (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
  exact .code path (next.next fixed h hold failed (by decide))

/-- At least one of two operands is missing. -/
theorem missingTwo (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + j) u.mem n old room last out cap rows [])
    (few : rows.length ≤ 1) (place : o ∈ [1994, 2240])
    (site : EvalSite E (evalEntry + BitVec.ofNat 64 o) u)
    (next : Failing p H lib post S base start E mine k 17) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have all := hold.all
  obtain ⟨t, path, failed⟩ := shortTwo linked room' o place all.1 all.2.2.2.1 all.2.2.2.2.2.1 read
    fixed.vecEven h.stack.first h.stack.last few fixed.third.read
    (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
  exact .code path (next.next fixed h hold failed (by decide))

end BtcLean.Impl.ISA.RV64.CoreEval
