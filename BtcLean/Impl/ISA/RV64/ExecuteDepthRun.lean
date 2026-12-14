import BtcLean.Impl.ISA.RV64.ExecuteDepthReturn

/-!
  # A checked RV64 btcd Execute rejection for 1,001 pushes

  The depth comparison occurs after dispatch. The trace records
  the full legal prefix, the excess push, the conversion from the
  resulting state and the public return instruction.

  Checked claims:
  * Execute on the constructor's selected script returns the
    stack-size error after 1,001 data pushes and one error copy.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}

/-- The state after the first excess push reaches the conversion
and the public return. The nil test is the reported verdict. -/
def DepthReturn (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old vm main ra g data index : Word) (bytes : List UInt8)
    (capacity : Nat) (tokens : List Script.Token) (start : State) (verdict : Bool) : Prop :=
  ∃ excess protect before t,
    ExcessPush p live m old vm main ra g data index bytes capacity tokens start excess ∧
    ViaConversion p protect respond (btcdRV64EngineStepBase + 1284) 16 0x5a8a0e 38
      excess before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    DepthRejected live m old vm main ra g bytes.length verdict t

/-- Execute on a returned engine dispatches all 1,001 tokens.
Step rejects the last depth and Execute forwards the copied error
through the checked public return. -/
theorem executePushOverLimit
    (ret : Returned p live respond old vm pair main alt r m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (ptr : (if len = 0 then r 10 else script) = data)
    (size : (if len = 0 then r 11 else len) = word bytes.length)
    (space : (if len = 0 then r 12 else sigCap) = capacity)
    (bound : bytes.length ≤ 10000) (seq : Spend.PushSequence bytes tokens)
    (depth : tokens.length = 1001) (box : DepthImages p live old m) (ra : Word)
    (even : ra &&& ~~~1 = ra) (regions : DepthLive live protect old vm)
    (runtime : Runtime p respond protect (invoke s ra)) :
    DepthReturn p live respond m old vm main ra (r 27) data (if len = 0 then 1 else 0)
      bytes capacity.toNat tokens (invoke s ra) false := by
  obtain ⟨t, pushed⟩ := executePushLimit ret env images image ctx code dispatch table
    stack free apart frame array ptr size space bound seq depth ra
  obtain ⟨_, _, _, _, _, _, _, _, _, prefixRun, _, _, finalPush, done, _⟩ := id pushed
  have atLimit : Runtime p respond protect t :=
    fun _ trace => runtime _ ((prefixRun.trans finalPush).trans trace)
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, via, copy⟩ := done.boxDepth env images ctx (returnedFrame success).engine free
    clear box regions atLimit
  have layout := ctx.access.layout
  obtain ⟨before, w, run, decoded, last, rejected⟩ :=
    copy.finish images box (region layout.read env.read) (aligned layout.read layout.aligned) even
  exact ⟨t, protect, before, w, pushed, via.append run, decoded, last, rejected⟩

end BtcLean.Impl.ISA.RV64.Execute
