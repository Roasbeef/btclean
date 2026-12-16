import BtcLean.Impl.ISA.X86.ExecuteObservePositive
import BtcLean.Impl.ISA.X86.ExecuteFalseReturn

/-!
  # Returning a nil x86-64 Script error after a true pop

  The final check sees a true Boolean and a nil pop error. Three
  checked returns carry the nil error interface to the caller.

  Checked claims:
  * The real condition and caller returns preserve memory and yield the nil interface.
  * The final condition accepts without constructing an error.
  * The loop and public wrapper return through their saved links.
  * Execute restores the caller and preserves the post-pop depth.
  * A single positive constant leaves the stack at depth zero.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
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

/-- With a true Boolean and no pop error, CheckErrorCondition
returns a nil error to the execution loop. -/
theorem leaveTrue
    (mapped : Mapped btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition m)
    (ex : UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 328)
    (yes : r 0 = 1) (nil : r 3 = 0)
    (saved : readLE m (sp + 368) 8 = sp + 400)
    (link : readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 56) :
    RunToRet (some p) ⟨btcdAMD64CheckErrorConditionBase + 314, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase + 56 ∧ t.regs 4 = sp + 384 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64CheckErrorConditionBase
        btcdAMD64CheckErrorCondition.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 376) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The public RET delivers nil error words and preserves the
post-pop depth d. The error-table test determines the verdict. -/
def AcceptedAt (live : Word → Prop) (m : Memory) (old fs vm bp ra g : Word)
    (verdict : Bool) (d : Nat) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 4 = old + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧
  t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
  readLE t.mem (vm + 296) 8 = word d ∧ Preserved live old 296 m t.mem ∧
  (t.regs 0 == 0) = verdict

/-- The public caller sees both nil error words after the final RET.
The observed table test determines the verdict. -/
def Accepted (live : Word → Prop) (m : Memory) (old fs vm bp ra g : Word)
    (verdict : Bool) (t : State) : Prop :=
  AcceptedAt live m old fs vm bp ra g verdict 0 t

/-- The real condition and caller returns preserve memory and yield the nil interface. -/
theorem ObservedAt.finishExact {d : Nat} (obs : ObservedAt live m old fs vm bp ra g 1 d t)
    (images : Images p live old m)
    (checks : CheckImages p live old m) (read : UserSpan p.readable (child old) 440)
    (canonical : ra.toNat < 2 ^ 47) :
    Returns p t (fun u => u.mem = t.mem ∧ AcceptedAt live m old fs vm bp ra g true d u) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, yes, nil, _, depth, saved, links, kept⟩ := obs
  dsimp only at addr top thread seg lo hi yes nil depth saved links kept
  subst pc tls
  have method := checks.check.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  obtain ⟨caller, original, outer, base, inner⟩ := links
  obtain ⟨_, ⟨pc, a, fl, heap, tls⟩, call, _, ret, dest, stack, _, tg, seg, l, h,
    mem, table, value⟩ :=
    leaveTrue (f := flags) (fs := fs) method.1 method.2.1 read top yes nil saved inner
  dsimp only at dest stack tg seg l h mem table value
  subst pc heap tls
  obtain ⟨_, ⟨pc, b, fl', heap, tls⟩, run, _, last, back, sp', _, g', seg, l', h',
    same, tab, obj⟩ :=
    leaveLoop (f := fl) (fs := fs) loop.1 loop.2.1 read stack base outer
  dsimp only at back sp' g' seg l' h' same tab obj
  subst pc heap tls
  obtain ⟨before, u, tail, decoded, finalStep, pc, rsp, bp', goroutine, segment, low, high,
    endMem, typ, data⟩ :=
    leaveWrapper (f := fl') (fs := fs) wrapper.1 wrapper.2.1 read sp' original caller canonical
  have result : u.regs 0 = 0 := typ.trans (tab.trans table)
  have ptr : u.regs 3 = 0 := data.trans (obj.trans value)
  refine ⟨before, u, (call.tail ret).trans ((run.tail last).trans tail), decoded, finalStep,
    endMem, pc, rsp.trans (callerTop old), bp', goroutine.trans (g'.trans (tg.trans thread)),
    segment,
    low.trans (l'.trans (l.trans lo)), high.trans (h'.trans (h.trans hi)), result, ptr, ?_⟩
  rw [endMem, result]
  exact ⟨depth, kept, rfl⟩

/-- The three returns deliver a nil error to the original caller
and preserve the remaining stack depth. -/
theorem ObservedAt.finish {d : Nat} (obs : ObservedAt live m old fs vm bp ra g 1 d t)
    (images : Images p live old m)
    (checks : CheckImages p live old m) (read : UserSpan p.readable (child old) 440)
    (canonical : ra.toNat < 2 ^ 47) :
    Returns p t (AcceptedAt live m old fs vm bp ra g true d) := by
  obtain ⟨before, u, run, decoded, last, _, result⟩ :=
    obs.finishExact images checks read canonical
  exact ⟨before, u, run, decoded, last, result⟩

/-- Three checked returns deliver the nil error interface to the
original caller, restoring its stack pointer and saved base pointer. -/
theorem Observed.finish (obs : Observed live m old fs vm bp ra g 1 t)
    (images : Images p live old m)
    (checks : CheckImages p live old m) (read : UserSpan p.readable (child old) 440)
    (canonical : ra.toNat < 2 ^ 47) :
    Returns p t (Accepted live m old fs vm bp ra g true) := by
  exact ObservedAt.finish (d := 0) obs images checks read canonical

/-- A positive constant returns from public Execute with a nil error.
One byte allocation and one conversion occur between the checked runs. -/
theorem executePositive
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
    (ra : Word) (link : ra.toNat < 2 ^ 47)
    (calls : PositiveCalls p live respond m s.mem old fs vm main (r 5) ra (r 14) op n
      (invoke s ra)) :
    ∃ buf before t, ViaPositive p respond old fs (r 14) buf (invoke s ra) before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
      Accepted live m old fs vm (r 5) ra (r 14) true t := by
  obtain ⟨buf, v, run, observed⟩ := positiveObserved ret env images ctx code push support elem
    stack free apart drop checks room size lo hi opcode ra calls
  obtain ⟨before, t, tail, decoded, last, done⟩ :=
    observed.finish images checks (region ctx.access.layout.read env.read) link
  exact ⟨buf, before, t, run.append tail, decoded, last, done⟩


end BtcLean.Impl.ISA.X86.Execute
