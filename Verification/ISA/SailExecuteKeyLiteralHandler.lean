import SailExecuteKeyLiteralPush

/-!
  # Paired RV64 dispatch for a non-pushing locking opcode

  Reuse the restricted read and dispatch paths at the same
  call boundaries as the ordinary execution proof. A charged
  handler needs the caller's original frame.

  Checked claims:
  * Widening the fetch policy keeps the same tokenizer return,
    charged frame and handler state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions)
open Execute (HandlerFrame ReadPath)

set_option maxRecDepth 65536

variable {m : Memory} {s t u v : State}

/-- The tokenizer trace and its exact read result survive the
change to the ordinary client permissions. -/
theorem readPath {sp vm g data : Word} {bytes rest : List UInt8} {token : Script.Token}
    {pos cap ordinal charge : Nat}
    (read : ReadPath policy sp vm g data bytes pos cap ordinal charge token rest s t) :
    ReadPath permissions sp vm g data bytes pos cap ordinal charge token rest s t := by
  obtain ⟨a, b, c, path, call, pre, pc, step, ret, tail, input, result⟩ := read
  exact ⟨a, b, c, path.mono allowed, call, pre.mono allowed, pc, liftStep allowed step,
    ret, tail.mono allowed, input, result⟩

/-- A charged opcode preserves the very same handler fields under
the ordinary client permissions. -/
theorem handlerFrame {vm main ra g data index : Word} {bytes : List UInt8}
    {pos cap depth ordinal charge : Nat}
    (h : HandlerFrame policy live m old vm main ra g data index bytes
      pos cap depth ordinal charge u v) :
    HandlerFrame permissions live m old vm main ra g data index bytes
      pos cap depth ordinal charge u v :=
  ⟨h.links, h.calls, h.fields, h.control, h.input, h.current,
    h.opcode, h.charged, h.header, h.previous, h.kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.readPath
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.handlerFrame

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
