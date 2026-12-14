import BtcLean.Impl.ISA.X86.ExecuteNopDispatch

/-!
  # Returning to x86-64 Step after OP_0 OP_NOP

  The dispatcher and opcode method return through their linked
  addresses. The initial OP_0 remains on the stack. The operation
  count has increased to one.

  Checked claims:
  * OP_NOP returns two zero error words to Step.
  * Execute on the returned engine reaches this point with the
    saved caller chain, the nil slice and the completed tokenizer.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t start : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}

/-- Step has regained its frame after OP_NOP, with the goroutine
and zero vector intact and both error words zero. -/
def NopBackAt (n : Nat) (heap : Memory) (sp fs vm g : Word) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = sp + 368 ∧
    t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
    t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.mem = nopOutputAt heap sp vm n

/-- Step has regained its frame after OP_NOP, with the goroutine
and zero vector intact and both error words zero. -/
def NopBack (heap : Memory) (sp fs vm g : Word) (t : State) : Prop :=
  NopBackAt 1 heap sp fs vm g t

/-- The linked handler and opcode method return nil to Step,
leaving the new operation count in the engine. -/
theorem Handler.nopAt {n : Nat}
    (req : Handler (nopStoresAt (nopInspect heap (child old)) (child old) vm n)
      (child old) fs vm g 97 t)
    (engine : Allocated p live old vm 440) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (keep : Preserved live old 296 m heap) (read : UserSpan p.readable (child old) 440) :
    Returns p t (NopBackAt n heap (child old) fs vm g) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, _, _, op, _, _, _, mem⟩ := req
  dsimp only at addr top thread seg lo hi op mem
  change pc = Opcode.target 97 at addr
  rw [nopTarget] at addr
  subst pc out tls
  have kept := nopOutputAt_kept n free keep engine
  obtain ⟨_, bp, link, saved, caller⟩ := nopOutputAt_links n (separate clear) heap
  obtain ⟨_, ⟨pc, a, fl, out, tls⟩, run, _, ret, next, pos, _, tg, segment, l, u, memory,
      nil, zero⟩ :=
    leaveNop (f := flags) (fs := fs) (code.dispatch.after kept).1 code.dispatch.2.1 read top
      op bp link
  dsimp only at next pos tg segment l u memory nil zero
  subst pc out tls
  obtain ⟨before, res, finish, decode, last, final, stack, base, thread', segment, l₂, u₂,
      same, err, value⟩ :=
    leaveOpcode (f := fl) (fs := fs) (code.execute.after kept).1 code.execute.2.1
      read pos saved caller
  exact ⟨before, res, (run.tail ret).trans finish, decode, last, final, stack, base,
    thread'.trans (tg.trans thread), segment, l₂.trans (l.trans lo), u₂.trans (u.trans hi),
    err.trans nil, value.trans zero, same⟩

/-- The selected handler and the opcode method both retire their
returns. Step receives nil from the second operation. -/
theorem Handler.nop
    (req : Handler (nopStores (nopInspect heap (child old)) (child old) vm)
      (child old) fs vm g 97 t)
    (engine : Allocated p live old vm 440) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (keep : Preserved live old 296 m heap) (read : UserSpan p.readable (child old) 440) :
    Returns p t (NopBack heap (child old) fs vm g) :=
  Handler.nopAt (n := 1) req engine code free clear keep read

/-- Step has one item, a finished script with a nil tokenizer error,
and both auxiliary stacks empty after the two opcode calls. -/
def AfterNop (live : Word → Prop) (m : Memory) (old fs vm main bp ra g : Word) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = child old + 128 ∧
  t.regs 5 = child old + 368 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
  StepData live m old vm main bp ra 0 0 0 1 t.mem ∧
  readLE t.mem (vm + 376) 8 = 1 ∧ readLE t.mem (vm + 160) 8 = 1 ∧
  readLE t.mem (vm + 248) 8 = 0 ∧ readLE t.mem (vm + 204) 4 = 2 ∧
  readLE t.mem (vm + 184) 8 = 2 ∧ readLE t.mem (vm + 360) 8 = 0 ∧
  readLE t.mem (vm + 328) 8 = 0

/-- Public Execute reaches Step after both linked dispatches with a
nil error interface, cursor two and the original nil slice in place. -/
theorem zeroNop (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [0, 97])
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (regions : DropLive live protect old vm main) (size : r 3 = 2) (ra : Word) :
    CheckedArrives p (invoke s ra) (AfterNop live m old fs vm main (r 5) ra (r 14)) := by
  obtain ⟨initial, t, run, req, data, _, idx, _⟩ :=
    secondAfterZero ret env images ctx code stack free apart item size (by decide)
      (by decide) rfl ra
  change TokenAt _ _ _ _ _ _ _ 1 97 t at req
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have engine := (returnedFrame success).engine
  have keep := data.2.2.2.2
  have ⟨_, _, _, _, _, _, _, receiver⟩ := data.1
  have method := images.method.after keep
  have read := region ctx.access.layout.read env.read
  obtain ⟨_, v, call, op⟩ :=
    req.call receiver method.1 method.2.1 read (region ctx.access.layout.write env.write)
      engine.1.2.1
  obtain ⟨_, _, _, _, _, _, _, _, mem, _, view, _, _, _, _, _, _, nil⟩ := req
  have context : NopContext t.mem vm := by rw [mem]; exact nopContext success clear ra
  obtain ⟨_, w, path, handler⟩ :=
    op.nop engine env ctx code free clear keep data.2.1.2.2.2.2 context
  obtain ⟨_, u, trace, _, last, dest, top, bp, g, seg, lo, hi, err, val, out⟩ :=
    handler.nop engine code free clear keep read
  have result := data.throughNop (out := nopOutput t.mem (child old) vm)
    regions free clear item (itemEngine success) (fun _ _ alive => engine.apart alive)
    (fun _ _ _ gap _ count => nopOutput_read gap count _)
  have cursor : readLE t.mem (vm + 204) 4 = 2 := by rw [mem]; exact secondCursor _ _ _ _
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (count : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 376).toNat) :
      readLE u.mem (vm + off) n = readLE t.mem (vm + off) n := by
    have gap := (separate clear).field off.toNat n fits
    simp only [BitVec.ofNat_toNat] at gap
    rw [out]
    exact nopOutput_read (fun i hi => le_trans (by decide) (gap i hi))
      (DisjointRead.atOffsets vm count) _
  have size' := view.size
  rw [BitVec.add_assoc] at size' nil
  have one : readLE u.mem (vm + 376) 8 = 1 := by
    rw [out]
    exact (nopOutput_links (separate clear) t.mem).1
  refine ⟨initial, u, run.trans (call.trans (path.trans (trace.tail last))),
    dest, top, bp, g, seg, lo, hi, err, val, out.symm ▸ result, one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (same _ _ (by decide) (by decide)).trans idx
  · exact (same _ _ (by decide) (by decide)).trans nil
  · exact (same _ _ (by decide) (by decide)).trans cursor
  · exact (same _ _ (by decide) (by decide)).trans size'
  · exact (same _ _ (by decide) (by decide)).trans context.2.1
  exact (same _ _ (by decide) (by decide)).trans context.2.2.1

end BtcLean.Impl.ISA.X86.Execute
