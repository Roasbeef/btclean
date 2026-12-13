import BtcLean.Impl.ISA.RV64.ExecutePositiveFinish

/-!
  # The RV64 final stack check for a positive constant

  The single positive push needs one byte allocation. The
  subsequent conversion copies the ignored error 28. Each
  response has its own protected ranges.

  Checked claims:
  * With the two explicit runtime contracts the linked public
    method reaches the final check on a depth-one stack.
  * The stored item points to the same byte the encoder wrote.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}

/-- A byte allocation and one conversion separate the checked
segments for the single positive constant. -/
def ViaPositive (p : Permissions) (respond : State → Option State)
    (old g buf : Word) (start stop : State) : Prop :=
  ∃ protect during mid, ViaNumber p protect respond (numberBase old) g buf start mid ∧
    ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 mid stop

/-- A checked continuation after the drop adds no runtime calls. -/
theorem ViaPositive.append (path : ViaPositive p respond old g buf start s)
    (tail : CheckedTrace p s t) : ViaPositive p respond old g buf start t := by
  obtain ⟨a, b, u, first, second⟩ := path
  exact ⟨a, b, u, first, second.append tail⟩

/-- The main item and engine miss the nested stack frames. The
allocator preserves the original slots. At the reached Step continuation
the conversion must also preserve the newly allocated payload byte. -/
def PositiveCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m heap : Memory) (old vm main ra g : Word) (op : UInt8) (n : Nat) (start : State) : Prop :=
  NumberStack p live old vm main ∧ Clear old main 24 ∧
  ∃ protect, NumberLive live protect old vm main ∧
    NumberRuntime p protect respond (numberBase old) g start ∧
    ∀ buf t, ViaNumber p protect respond (numberBase old) g buf start t →
      AfterPositive p live protect m heap old vm main ra g buf op n t →
      ∃ during, DropLive live during old vm main ∧ Span during buf 1 ∧ Runtime p respond during t

/-- On an engine returned for an empty scriptSig and an OP_1 through
OP_16 locking byte, Execute reaches the final condition check after
the two runtime calls. The main stack still contains the number. -/
theorem positiveCondition (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [op])
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (push : Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
      (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m)
    (room : (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat)
    (size : r 11 = 1) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word)
    (calls : PositiveCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)) :
    ∃ buf u, ViaPositive p respond old (r 27) buf (invoke s ra) u ∧
      PositiveCondition p live m old vm main ra (r 27) buf n u := by
  obtain ⟨frame, item, protect, regions, runtime, copy⟩ := calls
  obtain ⟨buf, t, path, result⟩ := firstPositive ret env images ctx code dispatch push support
    elem table stack free apart frame regions room size lo hi opcode ra runtime
  obtain ⟨during, alive, byte, helper⟩ := copy buf t path result
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨u, convert, dropped⟩ :=
    result.dropped h env images ctx regions frame clear item size free drop alive helper
  have data := result.data h regions frame clear item free alive byte dropped
  obtain ⟨_, v, run, _, last, done⟩ := dropped.positive data h env images ctx clear
  obtain ⟨w, tail, ready⟩ := done.check env images ctx
  exact ⟨buf, w, ⟨protect, during, t, path, convert.append ((run.tail last).trans tail)⟩, ready⟩

end BtcLean.Impl.ISA.RV64.Execute
