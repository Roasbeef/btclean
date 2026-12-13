import BtcLean.Impl.ISA.X86.ExecutePositiveData

/-!
  # Reaching the x86-64 condition check with the encoded byte

  From the public Execute entry, one allocation and one conversion
  separate the checked instruction segments. The latter must also
  preserve the byte returned by the former and filled by PushInt.

  Checked claims:
  * With an empty unlocking script and a single positive constant,
    the final condition receives a readable one-byte slice.
  * The byte equals the positive number denoted by the opcode.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- A byte allocation and one conversion separate the checked
segments for the single positive constant. -/
def ViaPositive (p : Permissions) (respond : State → Option State)
    (old fs g buf : Word) (start stop : State) : Prop :=
  ∃ protect during mid, ViaNumber p protect respond (numberBase old) fs g buf start mid ∧
    ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 mid stop

/-- A checked continuation after the drop adds no runtime calls. -/
theorem ViaPositive.append (path : ViaPositive p respond old fs g buf start s)
    (tail : CheckedTrace p s t) : ViaPositive p respond old fs g buf start t := by
  obtain ⟨a, b, u, first, second⟩ := path
  exact ⟨a, b, u, first, second.append tail⟩

/-- The main item and engine miss the nested stack frames. The
allocator preserves the original slots. At the reached Step continuation
the conversion must also preserve the newly allocated payload byte. -/
def PositiveCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m heap : Memory) (old fs vm main bp ra g : Word) (op : UInt8) (n : Nat)
    (start : State) : Prop :=
  NumberStack p live old vm main ∧ DisjointRead main 24 (child old) 440 ∧
  ∃ protect, NumberLive live protect old vm main ∧
    NumberRuntime p protect respond (numberBase old) fs g start ∧
    ∀ buf t, ViaNumber p protect respond (numberBase old) fs g buf start t →
      AfterPositive p live protect m heap old fs vm main bp ra g buf op n t →
      ∃ during, DropLive live during old vm main ∧ Span during buf 1 ∧ Runtime p respond during t

/-- After the allocation and the ignored error conversion, Execute
enters the final condition with the one-byte number still readable. -/
theorem positiveCondition
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [op])
    (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (size : r 3 = 1) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word)
    (calls : PositiveCalls p live respond m s.mem old fs vm main (r 5) ra (r 14) op n
      (invoke s ra)) :
    ∃ buf u, ViaPositive p respond old fs (r 14) buf (invoke s ra) u ∧
      AtCondition live m old fs vm main (r 5) ra (r 14) buf 1 9 u ∧
      Payload p old vm buf n u.mem := by
  obtain ⟨frame, item, protect, regions, runtime, copy⟩ := calls
  obtain ⟨buf, t, path, result⟩ := firstPositive ret env images ctx code push support elem
    stack free apart frame regions item room size lo hi opcode ra runtime
  obtain ⟨during, alive, byte, helper⟩ := copy buf t path result
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨u, convert, dropped⟩ :=
    result.dropped h env images ctx regions frame clear item size free drop alive helper
  obtain ⟨data, payload⟩ := result.data h regions frame clear item free alive byte dropped
  obtain ⟨_, v, run, _, last, done, mem⟩ := dropped.finish data h env images ctx clear
  obtain ⟨_, w, tail, ready, same⟩ := done.check env images ctx clear item free
  refine ⟨buf, w, ⟨protect, during, t, path, convert.append ((run.tail last).trans tail)⟩,
    ready, ?_⟩
  rw [same, mem]
  exact payload.check

end BtcLean.Impl.ISA.X86.Execute
