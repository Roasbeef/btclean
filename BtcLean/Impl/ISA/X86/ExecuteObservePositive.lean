import BtcLean.Impl.ISA.X86.ExecutePopPositive

/-!
  # The x86-64 positive Boolean result

  The final stack check pops the single number and tests the byte
  written by PushInt. The caller observes a true result with a nil
  error and the main stack is now empty.

  Checked claims:
  * Every buffer capacity admits the same positive pop and retains the read byte.
  * The pop consumes the same number that the opcode produced,
    regardless of the script length.
  * From public Execute, the positive test uses one allocation and
    one conversion of the ignored alternate stack error.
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

/-- Every buffer capacity admits the same positive pop and retains the read byte. -/
theorem Removed.numberAt {pk : List UInt8} {width : Word}
    (req : Removed live m heap old fs vm bp ra (r 14) buf 1 width t)
    (byte : Payload p old vm buf n heap) (pos : 0 < n) (bound : n ≤ 16)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) :
    Returns p t (fun v => readLE v.mem buf 1 = BitVec.ofNat 64 n ∧
      Observed live m old fs vm bp ra (r 14) 1 v) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, ptr, size, _, nil, _, mem, depth, base,
    link, caller, outer, kept⟩ := req
  dsimp only at addr top thread seg lo hi ptr size nil mem depth base link caller outer kept
  subst pc tls
  have data := byte.pop
  rw [← mem] at data
  have image := images.pop.after kept
  obtain ⟨before, u, run, decoded, last, dest, stack, base', tg, segment, l, h, same,
    value, err, obj⟩ :=
    leavePopPositive (f := flags) (fs := fs) image.1 image.2.1
      (region ctx.access.layout.read env.read)
      top base link nil size ptr data.2.1 data.1 pos bound
  refine ⟨before, u, run, decoded, last, ?_, dest, stack, base', tg.trans thread, segment,
    l.trans lo, h.trans hi, value, err, obj, ?_⟩
  · rw [same]; exact data.1
  rw [same]
  exact ⟨depth, caller, outer, kept⟩

/-- The final condition reads the encoded number and sees
a nonzero byte for any script that supplied the singleton item. -/
theorem Removed.number {pk : List UInt8}
    (req : Removed live m heap old fs vm bp ra (r 14) buf 1 9 t)
    (byte : Payload p old vm buf n heap) (pos : 0 < n) (bound : n ≤ 16)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) :
    Returns p t (Observed live m old fs vm bp ra (r 14) 1) := by
  obtain ⟨before, u, run, decoded, last, _, obs⟩ :=
    req.numberAt byte pos bound env images ctx
  exact ⟨before, u, run, decoded, last, obs⟩

/-- The one-byte number survives the pop, and the Boolean test
returns true to the final condition with a nil error. -/
theorem Removed.positive (req : Removed live m heap old fs vm bp ra (r 14) buf 1 9 t)
    (byte : Payload p old vm buf n heap) (pos : 0 < n) (bound : n ≤ 16)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [op]) :
    Returns p t (Observed live m old fs vm bp ra (r 14) 1) := by
  exact req.number byte pos bound env images ctx

/-- A single OP_1 through OP_16 after an empty unlocking script
returns a true Boolean to the final condition check in Execute. -/
theorem positiveObserved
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
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (size : r 3 = 1) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word)
    (calls : PositiveCalls p live respond m s.mem old fs vm main (r 5) ra (r 14) op n
      (invoke s ra)) :
    ∃ buf u, ViaPositive p respond old fs (r 14) buf (invoke s ra) u ∧
      Observed live m old fs vm (r 5) ra (r 14) 1 u := by
  have item := calls.2.1
  obtain ⟨buf, t, path, req, byte⟩ := positiveCondition ret env images ctx code push support elem
    stack free apart drop room size lo hi opcode ra calls
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, run, removed⟩ := req.remove success env checks ctx clear item free
  obtain ⟨_, v, tail, _, last, result⟩ := removed.positive byte lo hi env checks ctx
  exact ⟨buf, v, path.append (run.trans (tail.tail last)), result⟩


end BtcLean.Impl.ISA.X86.Execute
