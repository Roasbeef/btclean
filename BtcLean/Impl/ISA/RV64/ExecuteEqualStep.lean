import BtcLean.Impl.ISA.RV64.ExecuteHashStep
import BtcLean.Impl.ISA.RV64.ExecuteEqualSelect

/-!
  # OP_EQUALVERIFY from a live Step on RV64

  The source opcode may follow any number of unlocking pushes.
  Step enters executeOpcode with a width-one token and the
  dispatcher charges exactly one operation before the call.

  Checked claims:
  * The active engine reaches the handler with its stack intact.
  * The trace stops at the linked entry, before comparing the operands.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


/-- The linked EQUALVERIFY call carries no inline payload. -/
def equalVerifyToken : Script.Token := ⟨136, []⟩

/-- The active Step reads byte 136, charges it once and passes the
actual record to opcodeEqualVerify with all header slots intact. -/
def AtEqualVerify (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g data index : Word) (bytes : List UInt8)
    (pos cap d ordinal count : Nat) (step w : State) : Prop :=
  (∃ t, ReadPath p (base old) vm g data bytes pos cap ordinal count equalVerifyToken
      (bytes.drop (pos + 1)) step t ∧ CheckedTrace p t w ∧
    w.mem = hashMemory t.mem (dispatchBase old) vm count) ∧
  HandlerCall 136 btcdRV64OpcodeEqualVerifyBase (btcdRV64DispatchOpcodeBase + 1632)
    (dispatchBase old) vm g w ∧
  HandlerFrame p live m old vm main ra g data index bytes pos cap d ordinal count step w

/-- At a represented OP_EQUALVERIFY byte in the active script, with a
legal stack depth and charge budget, Step reaches the actual called
handler. No property of the stack contents is required. -/
theorem PushReady.equalVerify
    (ready : PushReady live m old vm main ra (r 27) data index bytes pos capacity.toNat
      d ordinal count step)
    (valid : index = 0 ∨ index = 1)
    (success : Success p live old vm pair m r script len sigCap main alt s)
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
    (inside : pos < bytes.length) (byte : bytes[pos] = 136) :
    CheckedArrives p step (AtEqualVerify p live m old vm main ra (r 27) data index bytes pos
      capacity.toNat d ordinal count step) := by
  have parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) =
      some (equalVerifyToken, bytes.drop (pos + 1)) := by
    rw [byte]
    rfl
  obtain ⟨t, path, layout, h, method, active, outside, room, records, fields⟩ :=
    ready.readHandler valid success env images image ctx code dispatch clear free frame array
      bound small inside parsed
  have engine := (returnedFrame success).engine
  have next := path
  rw [← pushTop old] at next
  obtain ⟨u, run, req⟩ := next.chargePassing (by decide) (by decide) (by decide)
    (by decide) limit method code.2.1 h layout.guard room table records
    (engine.apart image.records) fields
  obtain ⟨w, finish, call, mem⟩ := req.enterHandler (op := 136)
    (dest := btcdRV64OpcodeEqualVerifyBase) (ret := btcdRV64DispatchOpcodeBase + 1632)
    (by decide) (run.mapped active dispatch.2.1.2) dispatch.2.1 h layout.guard outside
    (engine.apart image.guard) room table records
    (by intro r _ loaded; exact selectEqual (r := r) loaded dispatch.2.1)
  have trace := run.trans finish
  exact ⟨w, path.trace.trans trace, ⟨t, path, trace, mem⟩, call,
    path.handlerFrame ready (by rfl) mem env image ctx layout engine clear free frame h array⟩

end BtcLean.Impl.ISA.RV64.Execute
