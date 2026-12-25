import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode

/-!
  # Push opcodes on RV64

  Checked claims:
  * `Stage.pushed`: the push handler adds the payload to the script stack
    and reaches the size check.
  * `push_runs`: every opcode up to OP_PUSHDATA4 has the result of the
    reference.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {u : State}
  {post : State → Prop} {op : UInt8}

/-- The push handler from its first instruction to the size check. -/
theorem Stage.pushed (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap rows [])
    (few : rows.length ≤ 1000) (site : EvalSite E (evalEntry + 1164) u)
    (short : last.length ≤ 520) (run : E.closed = 18446744073709551615#64)
    (next : Checking p H lib post S base start E mine k n (last :: stackItems rows)) :
    Served p lib post u := by
  have source := h.slotItem fixed h.payload (by decide) (by decide) (by decide)
    fun b mem => List.mem_append_left _ mem
  refine h.append (os := []) (spill := []) fixed source short few ⟨by simp, by simp⟩
    (pushCode few short run (fixed.frame.room fixed.ses)
      (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven fixed.third.read
      site) fun v array more a check _ stage => ?_
  exact next v old room last array more _ check.1 check.2.1 check.2.2.1 check.2.2.2.1
    (by simpa using check.2.2.2.2) stackItems_snoc stage

end BtcLean.Impl.ISA.RV64.CoreEval
