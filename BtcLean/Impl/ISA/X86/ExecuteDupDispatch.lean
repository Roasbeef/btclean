import BtcLean.Impl.ISA.X86.ExecuteDupLayout

/-!
  # Returning from the checked x86-64 OP_DUP dispatch

  The handler calls DupN for one copy and restores the saved
  dispatch and opcode frames. All three return instructions
  load their destinations from the reached stack.

  Checked claims:
  * The handler returns to Step with nil error, the incremented
    stack depth, and the original and new headers sharing a slice.
-/


namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}

/-- All memory effects of OP_DUP after entering the selected handler. -/
def dupOutput (heap : Memory) (sp vm main : Word) (n d : Nat) (ptr len cap : Word) : Memory :=
  dupMemory (dupCall (nopOutputAt heap sp vm n) (dupBase sp)) (dupBase sp) vm
    (sp + 32) main d ptr len cap

/-- Step receives nil after the helper, dispatcher and opcode method
return. The original and appended slots agree on all three words. -/
def DupBack (heap : Memory) (sp fs vm g main : Word) (n d slots : Nat)
    (ptr len cap : Word) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = sp + 128 ∧
    t.regs 5 = sp + 368 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
    t.mem = dupOutput heap sp vm main n d ptr len cap ∧
    SliceAt t.mem (vm + 288) main (word (d + 2)) (word slots) ∧
    SliceAt t.mem (StackPush.slot main d) ptr len cap ∧
    SliceAt t.mem (StackPush.slot main (d + 1)) ptr len cap

/-- The linked OP_DUP handler, including the call to DupN, returns
to Step with a copy of the original top slice in the next slot. -/
theorem Handler.dup
    (req : Handler (nopStoresAt (nopInspect heap (child old)) (child old) vm n)
      (child old) fs vm g 118 t)
    (bound : d + 1 ≤ 1000) (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (ctx : Parsing p live m old g data pk)
    (code : DispatchImages p live old m)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (deep : DupFrame p live old vm main slots)
    (space : PushSpace p (child old) vm main data size (d + 1) slots)
    (free : StackClear live old) (clear : Clear old vm 440)
    (keep : Preserved live old 296 m heap)
    (room : (readLE m (g + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (head : SliceAt (nopOutputAt heap (child old) vm n) (vm + 288) main (word (d + 1))
      (word slots))
    (slice : SliceAt (nopOutputAt heap (child old) vm n) (StackPush.slot main d) ptr len cap) :
    Returns p t (DupBack heap (child old) fs vm g main n d slots ptr len cap) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, recv, _, _, _, _, _, mem⟩ := req
  dsimp only at addr top base thread seg lo hi recv mem
  change pc = Opcode.target 118 at addr
  rw [dupTarget] at addr
  change out = nopOutputAt heap (child old) vm n at mem
  subst pc out tls
  have kept := nopOutputAt_kept n free keep engine
  have disp := code.dispatch.after kept
  obtain ⟨_, ⟨pc, a, fa, out, tls⟩, path, start, rsp, bp, tg, seg, l, u, obj, one, link⟩ :=
    callDup (f := flags) (fs := fs) disp.1 disp.2.1 deep.write engine.1.2.1
      (top.trans (dupTop _).symm) recv
  dsimp only at start rsp bp tg seg l u obj one link
  subst pc out tls
  have guard := deep.outside _ _ ctx.guard ctx.apart
  have flag := deep.outside _ _ env.protectedFlag env.separate
  have goroutine := tg.trans thread
  have fits := space.fits
  obtain ⟨_, ⟨pc, b, fb, out, tls⟩, run, _, ret, back, rsp', bp', tg', seg', l', u',
      nil, zero, store, fields⟩ :=
    dupOne (r := a) (f := fa) (fs := fs) bound
      (Eval.preserve path (helper.after kept).1 helper.2.1) helper.2.1 space
      deep.read deep.write deep.engine deep.array flag engine.1.2.1 deep.items env.flag rsp
      (by rw [goroutine]; exact ctx.access.guard)
      (by erw [goroutine, (guard.storeField 128 8 (by decide)).read_store,
          kept _ _ ctx.guard ctx.apart]
          exact room)
      obj one (((flag.storeField 128 8 (by decide)).read_store _ _).trans
        (env.after kept).disabled)
      (dupCall_slice (deep.engine.field 288 24 (by decide)) head)
      (dupCall_slice (deep.array.field (24 * d) 24 (by omega)) slice)
      (Scan.read_eight ..)
  dsimp only at back rsp' bp' tg' seg' l' u' nil zero store fields
  rw [bp.trans base] at store
  subst pc out tls
  have stack := region ctx.access.layout.read env.read
  have through := path.trans (run.tail ret)
  have same := dupCall_stack space (separate clear)
    (nopOutputAt heap (child old) vm n) ptr len cap
  obtain ⟨_, fp, dest, saved, caller⟩ := nopOutputAt_links n (separate clear) heap
  obtain ⟨_, ⟨pc, c, fc, out, tls⟩, leave, _, exit, endAt, pos, _, g₂, tls₂, l₂, u₂,
    mem, err, value⟩ :=
    leaveDupDispatch (f := fb) (fs := fs) (Eval.preserve through disp.1 disp.2.1)
      disp.2.1 stack (rsp'.trans (dupTop _)) ((same 32 (by decide)).trans fp)
      ((same 40 (by decide)).trans dest)
  dsimp only at endAt pos g₂ tls₂ l₂ u₂ mem err value
  subst pc out tls
  have full := through.trans (leave.tail exit)
  obtain ⟨before, v, finish, decode, last, final, stack', frame, g₃, tls₃, l₃, u₃,
      mem, left, right⟩ :=
    leaveOpcode (f := fc) (fs := fs) (Eval.preserve full (code.execute.after kept).1
      code.execute.2.1) code.execute.2.1 stack pos ((same 112 (by decide)).trans saved)
      ((same 120 (by decide)).trans caller)
  refine ⟨before, v, full.trans finish, decode, last, final, stack', frame,
    g₃.trans (g₂.trans (tg'.trans goroutine)), tls₃, l₃.trans (l₂.trans (l'.trans (l.trans lo))),
    u₃.trans (u₂.trans (u'.trans (u.trans hi))), left.trans (err.trans nil),
    right.trans (value.trans zero), mem, ?_⟩
  rw [mem]
  exact fields

end BtcLean.Impl.ISA.X86.Execute
