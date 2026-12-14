import BtcLean.Impl.ISA.RV64.EvalMalformed
import BtcLean.Impl.ISA.RV64.EvalNopCursor

/-!
  # A malformed push after an RV64 OP_NOP prefix

  Checked claims:
  * Even after 201 OP_NOPs the reader reports a truncated length
    or payload before the operation count check.
  * The checked return preserves the original caller and reports
    status 15 if requested.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail bytes : List UInt8}

/-- A malformed token after up to 201 OP_NOPs in a base script
within the byte limit returns false with SCRIPT_ERR_BAD_OPCODE. -/
theorem returns_malformedNops {count : Nat}
    (prog : Program p m base sp guard canary r data stop bytes)
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length) (small : bytes.length ≤ 10000)
    (shape : bytes = List.replicate count 97 ++ op :: tail)
    (limit : count ≤ 201) (bad : Script.Token.read op tail = none) :
    Returns p ⟨base, r, m⟩ (Failed 15 r m sp) := by
  obtain ⟨t, path, waiting, _, frame, reader, atEnd, view, saved, exit⟩ :=
    readerAfterNops prog env apart readable small shape limit
  have fits : count + (op :: tail).length ≤ bytes.length := by simp [shape]
  exact Returns.prepend path
    (returns_malformedAt prog waiting frame reader atEnd view exit
      (prog.script.1.field _ _ fits) (readable.field _ _ fits) bad)

end BtcLean.Impl.ISA.RV64.Eval
