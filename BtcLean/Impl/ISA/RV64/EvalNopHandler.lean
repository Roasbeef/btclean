import BtcLean.Impl.ISA.RV64.EvalFirstHandler
import BtcLean.Impl.ISA.RV64.EvalNopCursor

/-!
  # RV64 dispatch after a loop prefix

  Checked claims:
  * After any legal OP_NOP prefix the linked interpreter reaches
    the correct handler for OP_0 or a one-byte opcode other than
    OP_CODESEPARATOR.
  * The saved position equals the number of OP_NOPs. A counted
    opcode after 201 OP_NOPs reaches the count error before the
    table can be read.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop canary guard : Word} {r : Nat → Word}
  {m : Memory} {p : Permissions} {count : Nat} {op : UInt8} {bytes tail : List UInt8}

/-- At any legal prefix length, dispatch selects the linked target
using the actual operation count and leaves the caller frame intact. -/
theorem handlerAfterNops (prog : Program p m base sp guard canary r data stop bytes)
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length) (small : bytes.length ≤ 10000)
    (shape : bytes = List.replicate count 97 ++ op :: tail) (limit : count ≤ 201)
    (kind : op = 0 ∨ 78 < op.toNat) (ordinary : op.toNat ≠ 171)
    (read : 78 < op.toNat → CopiesOpcode op count → op.toNat - 79 ≤ 107 →
      DataAccess p.readable (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    CheckedArrives p ⟨base, r, m⟩ (AtHandler p m r base sp guard canary stop count count op) := by
  obtain ⟨t, path, waiting, mask, frame, reader, atEnd, view, saved, exit⟩ :=
    readerAfterNops prog env apart readable small shape limit
  obtain ⟨u, run, decoded, after, same, out⟩ :=
    readTokenKeeping waiting frame exit prog.write prog.size prog.ptr reader atEnd view kind
  obtain ⟨v, dispatch, result⟩ :=
    handlerAt prog decoded after (same.trans mask) out limit ordinary
      env.table env.tableSafe.1 env.tableSafe.2 read
  exact ⟨v, (path.trans run).trans dispatch, result⟩

end BtcLean.Impl.ISA.RV64.Eval
