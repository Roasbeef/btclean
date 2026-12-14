import BtcLean.Impl.ISA.X86.ExecuteFalseBox

/-!
  # Returning to the x86-64 Execute caller with error 10

  The final conversion returns to the condition method. Its two
  result registers survive the returns through the loop and the
  public Execute wrapper. The resulting error table is nonzero.

  Checked claims:
  * The wrapper returns ErrEvalFalse through the supplied caller
    link with the original base pointer and stack restored.
  * From a successful constructor, the single OP_0 case reaches
    this return through exactly two mapped conversions.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt bp ra g : Word} {s t : State}
  {respond : State → Option State} {f : Flags}

/-- The public method returns the copied ErrEvalFalse value while
retaining depth d. The non-nil error table gives the verdict. -/
def RejectedAt (live : Word → Prop) (m : Memory) (old fs vm bp ra g : Word)
    (verdict : Bool) (d : Nat) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 4 = old + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧
  t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 3) 10 0xad607b 44 ∧ readLE t.mem (vm + 296) 8 = word d ∧
  Preserved live old 296 m t.mem ∧ (t.regs 0 == 0) = verdict

/-- The public method has returned the copied ErrEvalFalse value.
The verdict is the observed nil test on the actual error table. -/
def Rejected (live : Word → Prop) (m : Memory) (old fs vm bp ra g : Word)
    (verdict : Bool) (t : State) : Prop :=
  RejectedAt live m old fs vm bp ra g verdict 0 t

/-- The public return pops the same slot previously used for the
constructor link, restoring the caller stack pointer. -/
theorem callerTop (old : Word) : child old + 440 = old + 208 := by
  exact (BitVec.add_assoc (child old) 432 8).symm.trans
    ((congrArg (· + 8) (caller old)).trans (BitVec.add_assoc old 200 8))

/-- The three checked returns preserve the error interface and
depth d through the public wrapper's RET. -/
theorem FalseCopyAt.finish {d : Nat} (copy : FalseCopyAt live m old fs vm bp ra g d t)
    (images : Images p live old m) (drop : DropImages p live old m)
    (checks : CheckImages p live old m) (read : UserSpan p.readable (child old) 440)
    (canonical : ra.toNat < 2 ^ 47) :
    Returns p t (RejectedAt live m old fs vm bp ra g false d) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, thread, seg, lo, hi, nz, err, saved, links, depth, kept⟩ := copy
  dsimp only at addr top thread seg lo hi nz err saved links depth kept
  subst pc tls
  have method := checks.check.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  have itab := drop.table.after kept
  obtain ⟨caller, original, outer, base, inner⟩ := links
  obtain ⟨_, ⟨pc, a, fl, heap, tls⟩, call, _, ret, dest, stack, _, tg, seg, l, h,
    mem, table, value⟩ :=
    leaveFalse (f := flags) (fs := fs) method.1 method.2.1 read top saved inner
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
  have result : u.regs 0 = btcdAMD64ErrorITabBase := typ.trans (tab.trans table)
  have ptr : u.regs 3 = rs 0 := data.trans (obj.trans value)
  refine ⟨before, u, (call.tail ret).trans ((run.tail last).trans tail), decoded, finalStep,
    pc, rsp.trans (callerTop old), bp', goroutine.trans (g'.trans (tg.trans thread)), segment,
    low.trans (l'.trans (l.trans lo)), high.trans (h'.trans (h.trans hi)), result, ?_⟩
  rw [endMem, ptr, result]
  exact ⟨nz, itab.1, err, depth, kept, rfl⟩

/-- Three checked returns deliver the same error interface to the
original caller. The final instruction is the public wrapper's RET. -/
theorem FalseCopy.finish (copy : FalseCopy live m old fs vm bp ra g t)
    (images : Images p live old m) (drop : DropImages p live old m)
    (checks : CheckImages p live old m) (read : UserSpan p.readable (child old) 440)
    (canonical : ra.toNat < 2 ^ 47) :
    Returns p t (Rejected live m old fs vm bp ra g false) := by
  exact FalseCopyAt.finish (d := 0) copy images drop checks read canonical

/-- The two copies between the Execute entry and its last instruction
box the ignored DropN error and the returned ErrEvalFalse value. -/
def ViaErrors (p : Permissions) (during finalLive : Word → Prop)
    (respond : State → Option State) (start stop : State) : Prop :=
  ∃ t, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start t ∧
    ViaConversion p finalLive respond (btcdAMD64CheckErrorConditionBase + 381)
      10 0xad607b 44 t stop

/-- The main item lies outside the shared stack. Both reached calls
return copies and preserve the live bytes for the corresponding call.
The runtime contracts only describe calling conventions and memory. -/
def ZeroCalls (p : Permissions) (live during finalLive : Word → Prop)
    (respond : State → Option State) (m : Memory) (old fs vm main bp ra g : Word)
    (start : State) : Prop :=
  DisjointRead main 24 (child old) 440 ∧
  DropLive live during old vm main ∧ RejectLive live finalLive old vm ∧
  Runtime p respond during start ∧
  ∀ t, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start t →
    Observed live m old fs vm bp ra g 0 t → Runtime p respond finalLive t

/-- With an engine returned for a single OP_0 and an empty unlocking
script, the linked Execute method returns the boxed error 10 to its
caller after exactly two external conversions. -/
theorem executeZero {during finalLive : Word → Prop}
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [0])
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (size : r 3 = 1) (ra : Word) (link : ra.toNat < 2 ^ 47)
    (calls : ZeroCalls p live during finalLive respond m old fs vm main (r 5) ra
      (r 14) (invoke s ra)) :
    ∃ before t, ViaErrors p during finalLive respond (invoke s ra) before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
      Rejected live m old fs vm (r 5) ra (r 14) false t := by
  obtain ⟨item, regions, finish, first, second⟩ := calls
  obtain ⟨v, run, observed⟩ := zeroObserved ret env images ctx code stack free apart
    item drop checks regions size ra first
  have clear := (objectsClear ret apart).1
  have layout := ctx.access.layout
  have read := region layout.read env.read
  obtain ⟨u, box, result⟩ :=
    observed.box checks drop read (region layout.write env.write) free clear finish
      (second v run observed)
  obtain ⟨before, t, tail, decoded, last, done⟩ := result.finish images drop checks read link
  exact ⟨before, t, ⟨v, run, box.append tail⟩, decoded, last, done⟩

end BtcLean.Impl.ISA.X86.Execute
