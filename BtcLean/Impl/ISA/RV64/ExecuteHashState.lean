import BtcLean.Impl.ISA.RV64.ExecuteHandlerFrame

/-!
  # The live OP_HASH160 entry on RV64

  The tokenizer and charge have advanced, but Step still
  records the current opcode. The held payload headers and all
  the enclosing links survive until the call.

  Checked claims:
  * The handler receives the original active stack.
  * The post-state retains the checked path through Next and executeOpcode.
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


open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- The handler receives a charged opcode, the next cursor and
the same live stack as at Step entry. -/
structure AtHash (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g data index : Word) (bytes : List UInt8)
    (pos cap d ordinal count : Nat) (step w : State) : Prop where
  /-- The checked Step reaches executeOpcode with a width-one token. -/
  path : ∃ t, ReadPath p (base old) vm g data bytes pos cap ordinal count hashToken
      (bytes.drop (pos + 1)) step t ∧ CheckedTrace p t w ∧
    w.mem = hashMemory t.mem (dispatchBase old) vm count
  /-- The actual call link and argument registers identify the handler. -/
  call : HashCall (dispatchBase old) vm g w
  /-- The saved links point back to executeOpcode and Step. -/
  links : readLE w.mem (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE w.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214
  /-- The enclosing callers retain their receivers and links. -/
  calls : SavedCalls w.mem (base old) vm ra
  /-- The active script and plain execution context are unchanged. -/
  fields : PushFields w.mem vm index
  /-- The engine's flags and witness information survive this step. -/
  control : PushControl vm step.mem w.mem
  /-- The tokenizer cursor advances by one. -/
  input : Input w.mem (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase btcdRV64Barrier bytes (pos + 1) cap
  /-- The tokenizer identifies the current opcode. -/
  current : (readLE w.mem (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal
  /-- The engine index has yet to advance. -/
  opcode : readLE w.mem (vm + 160) 8 = word ordinal
  /-- Execute has charged this operation. -/
  charged : readLE w.mem (vm + 376) 8 = word (count + 1)
  /-- The main stack still has its original depth. -/
  header : SliceAt w.mem (vm + 288) main (word d) 1003
  /-- All slots retain their pointer, size and capacity. -/
  previous : PriorSlots main 1003 step.mem w.mem
  /-- Protected memory agrees with the constructor input. -/
  kept : Preserved live old 296 m w.mem

/-- The token read, opcode charge and dispatch stores establish
the handler's live input on the original checked trace. -/
theorem ReadPath.atHash
    (path : ReadPath p (base old) vm g data bytes pos capacity.toNat ordinal count hashToken
      (bytes.drop (pos + 1)) step t)
    (ready : PushReady live m old vm main ra g data index bytes pos capacity.toNat d
      ordinal count step)
    (trace : CheckedTrace p t w) (call : HashCall (dispatchBase old) vm g w)
    (mem : w.mem = hashMemory t.mem (dispatchBase old) vm count)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (layout : ReadLayout p (base old) vm g data bytes)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (free : StackClear live old) (frame : DispatchStack p live old vm main)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    AtHash p live m old vm main ra g data index bytes pos capacity.toNat d
      ordinal count step w := by
  have reached := path.handlerFrame ready (by rfl) mem env image ctx layout engine clear free
    frame h array
  exact ⟨⟨t, path, trace, mem⟩, call, reached.links, reached.calls, reached.fields,
    reached.control, reached.input, reached.current, reached.opcode, reached.charged,
    reached.header, reached.previous, reached.kept⟩

end BtcLean.Impl.ISA.RV64.Execute
