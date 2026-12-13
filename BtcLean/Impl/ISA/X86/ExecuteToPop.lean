import BtcLean.Impl.ISA.X86.ExecutePop

/-!
  # Entering the x86-64 stack pop from the final condition check

  The original guard and execution frame cover CheckErrorCondition,
  PopBool and nipN. The linked calls use only four stack words
  before nipN starts.

  Checked claims:
  * The final check reaches the PopBool call with depth one.
  * PopBool calls nipN with the main stack address and a zero index.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf len capacity : Word} {s t : State}
  {pk : List UInt8}

/-- The linked images used by the final stack test. -/
structure CheckImages (p : Permissions) (live : Word → Prop) (old : Word) (m : Memory) : Prop where
  /-- The final condition check is executable. -/
  check : Loaded live old m btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition
    (UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
  /-- The Boolean pop is executable. -/
  pop : Loaded live old m btcdAMD64PopBoolBase btcdAMD64PopBool
    (UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
  /-- The indexed removal method is executable. -/
  nip : Loaded live old m btcdAMD64NipNBase btcdAMD64NipN
    (UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)

/-- The two saves before the PopBool call are in the checked stack frame. -/
theorem conditionStores_framed (m : Memory) (sp : Word) :
    Framed m (conditionStores m sp) sp 440 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

/-- The Boolean pop receives the main stack with the two caller
words in place. -/
def AtPop (m : Memory) (sp fs vm g : Word) (t : State) : Prop :=
  t.pc = btcdAMD64PopBoolBase ∧ t.regs 4 = sp + 320 ∧ t.regs 5 = sp + 368 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = vm + 288 ∧ t.mem = conditionStores m sp

/-- The completed plain script has a depth of one. The final
condition check calls PopBool on the engine's main stack. -/
theorem AtCondition.toPop (req : AtCondition live m old fs vm main bp ra (r 14) buf len capacity t)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (engine : Allocated p live old vm 440)
    (clear : Clear old vm 440) (free : StackClear live old) :
    CheckedArrives p t (AtPop t.mem (child old) fs vm (r 14)) := by
  obtain ⟨pc, rs, f, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, final, _, plain, head, _, kept⟩ := req
  dsimp only at addr top base thread seg lo hi ptr final plain head kept
  subst pc tls
  have image := images.check.after kept
  have layout := ctx.access.layout
  have write := region layout.write env.write
  have safe := separate (free _ _ image.2.2.1 image.2.2.2)
  have read : UserSpan p.readable vm 440 := engine.1.2.1
  have apart := separate clear
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, next, stack, saved, tg, seg, l, h,
    receiver, flag, nil, same⟩ :=
    conditionEntry (f := f) (fs := fs) image.1 image.2.1 safe write read apart top base
      (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, kept _ _ ctx.guard ctx.apart]; exact enough write ctx.room (by decide))
      ptr final plain
  dsimp only at next stack saved tg seg l h receiver flag nil same
  subst pc heap tls
  have code := image.1.afterStore 8 (child old + 400) (safe.storeField 368 8 (by decide))
  have depth := (apart.storeField 368 8 (by decide)).field 296 8 (by decide)
  have one : readLE out (vm + 296) 8 = 1 := by simpa [BitVec.add_assoc] using head.2.1
  have now := (depth.read_store out (child old + 400)).trans one
  obtain ⟨_, ⟨pc, b, flags, heap, tls⟩, clean, ready, pos, base', g, segment, l', h', recv,
    mem⟩ := cleanOne (f := fl) (fs := fs) code image.2.1 read now receiver flag nil
  dsimp only at ready pos base' g segment l' h' recv mem
  subst pc heap tls
  obtain ⟨_, u, call, dest, rsp, bp', g', segment, low, high, arg, result⟩ :=
    checkPop (f := flags) (fs := fs) code image.2.1 read now write recv (pos.trans stack)
  exact ⟨initial, u, run.trans (clean.trans call), dest, rsp, bp'.trans (base'.trans saved),
    g'.trans (g.trans (tg.trans thread)), segment, low.trans (l'.trans (l.trans lo)),
    high.trans (h'.trans (h.trans hi)), arg, result⟩

/-- The indexed removal call takes index zero and has both PopBool
and condition links on the stack. -/
def AtNip (m : Memory) (sp fs vm g : Word) (t : State) : Prop :=
  t.pc = btcdAMD64NipNBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = sp + 312 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = vm + 288 ∧ t.regs 3 = 0 ∧ t.mem = popStores (conditionStores m sp) sp

/-- The two condition stores preserve the guard and PopBool code.
The method pushes its own link and calls nipN. -/
theorem AtPop.toNip (req : AtPop heap (child old) fs vm (r 14) t)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (free : StackClear live old)
    (kept : Preserved live old 296 m heap) :
    CheckedArrives p t (AtNip heap (child old) fs vm (r 14)) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, mem⟩ := req
  dsimp only at addr top base thread seg lo hi ptr mem
  subst pc out tls
  have write := region ctx.access.layout.write env.write
  have image := images.pop.after kept
  have stores := conditionStores_framed heap (child old)
  have safe := separate (free _ _ image.2.2.1 image.2.2.2)
  have guard := stores _ _ (separate (free _ _ ctx.guard ctx.apart))
  obtain ⟨initial, u, run, dest, rsp, bp, g, segment, low, high, arg, index, same⟩ :=
    callNip (f := flags) (fs := fs) (stores.mapped safe image.1) image.2.1 safe write top base
      (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, guard, kept _ _ ctx.guard ctx.apart]; exact enough write ctx.room (by decide))
  exact ⟨initial, u, run, dest, rsp, bp, g.trans thread, segment, low.trans lo, high.trans hi,
    arg.trans ptr, index, same⟩

end BtcLean.Impl.ISA.X86.Execute
