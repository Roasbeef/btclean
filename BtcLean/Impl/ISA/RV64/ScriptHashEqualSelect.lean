import BtcLean.Impl.ISA.RV64.ExecuteEqualStep

/-!
  # OP_EQUAL from a live Step on RV64

  A P2SH locking script ends with OP_EQUAL, which leaves its Boolean on the
  stack. The dispatcher calls opcodeEqual directly.

  Checked claims:
  * The opcode byte 135 selects the handler with the linked return address.
  * Step reaches the handler with its stack intact.
  * The return site forwards the result to executeOpcode.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {live : Word → Prop}
  {old sp vm pair main ra data capacity index : Word} {bytes : List UInt8}
  {d pos ordinal count : Nat} {step : State}

private theorem enterPlain (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 1642, r, m⟩
      (HandlerArguments btcdRV64OpcodeEqualBase (btcdRV64DispatchOpcodeBase + 1658) r m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lowerPlain (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (byte : r 6 = 135) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 1596, r, m⟩
      (HandlerArguments btcdRV64OpcodeEqualBase (btcdRV64DispatchOpcodeBase + 1658) r m) := by
  rv_block mapped
  rw [byte, ite_eq_right (by decide)]
  rv_block mapped
  rw [byte, ite_eq_left (by decide)]
  apply enterPlain mapped ex

private theorem middlePlain (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (byte : r 6 = 135) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 1086, r, m⟩
      (HandlerArguments btcdRV64OpcodeEqualBase (btcdRV64DispatchOpcodeBase + 1658) r m) := by
  iterate 3
    rv_block mapped
    rw [byte, ite_eq_left (by decide)]
  apply lowerPlain mapped ex _
  exact byte

/-- The opcode byte selects the equality handler. -/
theorem selectPlainEqual (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 135) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩
      (HandlerArguments btcdRV64OpcodeEqualBase (btcdRV64DispatchOpcodeBase + 1658) r m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte, ite_eq_right (by decide)]
  rv_block mapped
  apply middlePlain mapped ex _
  rfl

/-- The dispatcher forwards the two result words of the handler. -/
theorem leavePlainEqual (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DispatchOpcodeBase + 1658, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 104 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- At an OP_EQUAL byte in the active script, Step reaches the handler. No
property of the stack contents is required. -/
theorem PushReady.equal
    (ready : PushReady live m old vm main ra (r 27) data index bytes pos capacity.toNat
      d ordinal count step)
    (valid : ScriptIndex index)
    (held : LoopObjects p live old vm pair main)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (bound : d ≤ 1000) (limit : count < 201) (small : bytes.length ≤ 10000)
    (inside : pos < bytes.length) (byte : bytes[pos] = 135) :
    CheckedArrives p step (fun w =>
      HandlerCall 135 btcdRV64OpcodeEqualBase (btcdRV64DispatchOpcodeBase + 1658)
        (dispatchBase old) vm (r 27) w ∧
      HandlerFrame p live m old vm main ra (r 27) data index bytes pos capacity.toNat d ordinal
        count step w) := by
  have parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) =
      some (⟨135, []⟩, bytes.drop (pos + 1)) := by
    rw [byte]
    rfl
  obtain ⟨t, path, layout, h, method, active, outside, room, records, fields⟩ :=
    ready.readHandler valid held env images image ctx code dispatch clear free frame array
      bound small inside parsed
  have engine := held.engine
  have next := path
  rw [← pushTop old] at next
  obtain ⟨u, run, req⟩ := next.chargePassing (by decide) (by decide) (by decide)
    (by decide) limit method code.2.1 h layout.guard room table records
    (engine.apart image.records) fields
  obtain ⟨w, finish, call, mem⟩ := req.enterHandler (op := 135)
    (dest := btcdRV64OpcodeEqualBase) (ret := btcdRV64DispatchOpcodeBase + 1658)
    (by decide) (run.mapped active dispatch.2.1.2) dispatch.2.1 h layout.guard outside
    (engine.apart image.guard) room table records
    (by intro r _ loaded; exact selectPlainEqual (r := r) loaded dispatch.2.1)
  exact ⟨w, path.trace.trans (run.trans finish), call,
    path.handlerFrame ready (by rfl) mem env image ctx layout engine clear free frame h array⟩

end BtcLean.Impl.ISA.RV64.Execute
