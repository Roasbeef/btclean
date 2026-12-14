import BtcLean.Impl.ISA.X86.ExecutePushCondition

/-!
  # Removing the last of several pushes in x86-64 btcd

  At the end of the locking script the engine runs the final
  condition test. Disabling CLEANSTACK allows more than one item.

  Checked claims:
  * The checked branch skips the singleton test when the flag is clear.
  * The final test calls PopBool and removes the top item at any
    legal positive depth, returning its three slice words.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- With CLEANSTACK disabled the engine reaches the nonempty
check without inspecting the main stack depth. -/
theorem cleanDisabled
    (mapped : Mapped btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition m)
    (ex : UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (read : UserSpan p.readable vm 440) (off : CleanOff m vm)
    (ptr : r 0 = vm) (final : r 3 = 1) (nil : r 1 = 0) :
    CheckedArrives p ⟨btcdAMD64CheckErrorConditionBase + 186, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckErrorConditionBase + 292 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = vm ∧ t.mem = m) := by
  x86_block mapped
  rw [nil]
  x86_block mapped
  simp only [zeroAdd, ptr]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [final, ite_eq_right (by decide)]
  x86_block mapped
  unfold CleanOff at off
  rw [off, nil]
  generalize ((readLE m (vm + 0) 4).truncate 32).zeroExtend 64 = x
  rw [ite_eq_left (by bv_decide)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ptr, rfl⟩

/-- The completed script reaches PopBool on a nonempty stack
when the clean-stack flag is clear. -/
theorem PushCondition.toPop (bound : d < 1000)
    (req : PushCondition live m old fs vm main bp ra (r 14) buf len capacity d t)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (engine : Allocated p live old vm 440)
    (clear : Clear old vm 440) (free : StackClear live old) :
    CheckedArrives p t (AtPop t.mem (child old) fs vm (r 14)) := by
  obtain ⟨pc, rs, f, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, final, _, ⟨plain, off, head, _, kept⟩⟩ := req
  dsimp only at addr top base thread seg lo hi ptr final plain off head kept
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
  have one : readLE out (vm + 296) 8 = word (d + 1) :=
    by simpa [BitVec.add_assoc] using head.2.1
  have now := (depth.read_store out (child old + 400)).trans one
  have away := (apart.storeField 368 8 (by decide)).field 0 4 (by decide)
  have policy : CleanOff (storeLE 8 out (child old + 368) (child old + 400)) vm := by
    unfold CleanOff
    erw [away.read_store out (child old + 400)]
    exact off
  obtain ⟨_, ⟨pc, b, flags, heap, tls⟩, clean, ready, pos, base', g, segment, l', h', recv,
    mem⟩ := cleanDisabled (f := fl) (fs := fs) code image.2.1 read policy receiver flag nil
  dsimp only at ready pos base' g segment l' h' recv mem
  subst pc heap tls
  obtain ⟨_, u, call, dest, rsp, bp', g', segment, low, high, arg, result⟩ :=
    checkPopDepth (f := flags) (fs := fs) code image.2.1 read now bound write recv
      (pos.trans stack)
  exact ⟨initial, u, run.trans (clean.trans call), dest, rsp, bp'.trans (base'.trans saved),
    g'.trans (g.trans (tg.trans thread)), segment, low.trans (l'.trans (l.trans lo)),
    high.trans (h'.trans (h.trans hi)), arg, result⟩

/-- A final condition call with a positive depth reaches the PopBool
continuation with the exact slice that occupied the top slot. -/
theorem PushCondition.remove (bound : d < 1000)
    (req : PushCondition live m old fs vm main bp ra (r 14) buf len capacity d t)
    (h : Success p live old fs vm pair m r script 0 sigCap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (clear : Clear old vm 440)
    (item : DisjointRead (StackPush.slot main d) 24 (child old) 440) (free : StackClear live old) :
    CheckedArrives p t (RemovedAt live m t.mem old fs vm bp ra (r 14) buf len capacity d) := by
  obtain ⟨initial, a, path, pop⟩ :=
    req.toPop bound env images ctx (returnedFrame h).engine clear free
  obtain ⟨_, _, _, _, _, _, _, _, _, outer, data⟩ := req
  obtain ⟨_, b, run, call⟩ := pop.toNip env images ctx free data.kept
  obtain ⟨_, u, tail, _, last, result⟩ :=
    call.removeAt outer data.header data.item data.kept bound h env images ctx clear item free
  exact ⟨initial, u, path.trans (run.trans (tail.tail last)), result⟩

end BtcLean.Impl.ISA.X86.Execute
