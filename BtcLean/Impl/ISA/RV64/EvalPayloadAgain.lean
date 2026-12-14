import BtcLean.Impl.ISA.RV64.EvalPayloadReuse

/-!
  # The next reader return from a populated RV64 interpreter

  Checked claims:
  * The original readable script and the first token's byte size
    give all permissions for the remaining suffix.
  * If the next payload fits, the call returns to the linked result
    test with the original buffer, new contents and exact read result.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory}
  {base sp guard canary data stop buf fresh ptr : Word}
  {r : Nat → Word} {loop call : State} {op next : UInt8} {tail rest : List UInt8}
  {token : Script.Token}

/-- The second reader returns with the original allocation and the
exact result of parsing the represented suffix, including errors. -/
theorem Following.reuse
    (state : Following p live base sp guard canary (data + word token.byteSize) stop
      buf fresh ptr r token.data m loop)
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (readable : Span p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (view : ScriptRange loop.mem (data + word token.byteSize) stop (next :: rest))
    (args : ReaderCall base loop.regs loop.mem call)
    (code : Text.Mapped call.pc coreRV64GetOp call.mem)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf token.data.length)
    (room : (Output.payload (next :: rest)).length ≤ token.data.length) :
    Returns p call (fun t => t.pc = base + 400 ∧ GetOp.Restored call.regs t.regs ∧
      Output.Preserved (slots sp) 112 (sp + 312) buf token.data.length loop.mem t.mem ∧
      Output.Holds t.mem (sp + 312) buf (buf + word token.data.length)
        (Output.payload (next :: rest)) ∧
      ReadResult (next :: rest) (data + word token.byteSize) (readLE t.mem (sp + 208) 8)
        (readLE t.mem (sp + 204) 4) (t.regs 10)) := by
  obtain ⟨_, ⟨top, _⟩, _, _, _, last, _, _, _, _, cur, _, _, vector, _, _, _, check, _⟩ := state
  rw [args.1, args.2.2.2.2.2.2.1] at code
  have count := (Script.Token.read_consumes parse).2.2.2
  have fits : token.byteSize + (next :: rest).length ≤ (op :: tail).length := by omega
  have read := readable.field _ _ fits
  have script := prog.script.1.field _ _ fits
  have below := prog.reader.script.1.field _ _ fits
  have byte : DataAccess p.readable (data + word token.byteSize) 1 :=
    ⟨by omega, by simpa using read.field 0 1 (by simp)⟩
  have ready : Reader p loop.mem base sp guard (data + word token.byteSize)
      (next :: rest).length :=
    ⟨code, prog.reader.exec, prog.reader.safe, clearSlots below script, byte,
      prog.reader.read, prog.reader.write,
      ⟨check.1, check.2.1, prog.reader.cell.2.2⟩, prog.reader.key⟩
  exact readAgain args top last prog.access prog.write prog.aligned prog.ready.exec.1
    ready view cur script prog.check.2.2.2.2.2.2.1 read env.caller env.child
    (env.script.field _ _ fits) env.key reader vector.1 room

end BtcLean.Impl.ISA.RV64.Eval.Payload
