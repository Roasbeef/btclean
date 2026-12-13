import BtcLean.Impl.ISA.X86.ExecuteZeroFrame

/-!
  # The first x86-64 OP_0 return to Step

  The first token selects the zero handler from the jump table.
  The main stack has spare capacity and the write barrier is off.
  The dispatcher and the opcode method both return a nil error.

  Checked claims:
  * The two checked returns restore the Step frame.
  * An empty unlocking script and an initial OP_0 on the width-one
    path leave a single nil slice on the main stack.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.Execute (itemApart)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s t : State} {f : Flags} {pk : List UInt8}
  {respond : State → Option State}

/-- Step has regained its frame and the push has returned a nil
error. The first stack item is a nil slice. -/
def AfterZero (live : Word → Prop) (m heap : Memory) (old fs vm main bp ra g : Word)
    (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = child old + 128 ∧
  t.regs 5 = child old + 368 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.mem = afterZero heap (child old) vm main bp ra ∧
  SliceAt t.mem (vm + 288) main 1 1003 ∧ SliceAt t.mem main 0 0 0 ∧
  Preserved live old 296 m t.mem

/-- The linked zero handler pushes the nil item and both the
dispatcher and executeOpcode return through their checked links. -/
theorem Handler.zero
    (req : Handler (dispatchMemory s.mem (child old) vm (r 5) ra 0) (child old) fs vm (r 14) 0 t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440) (read : UserSpan p.readable (child old) 440) :
    Returns p t (AfterZero live m s.mem old fs vm main (r 5) ra (r 14)) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, ptr, _, _, _, _, _, mem⟩ := req
  dsimp only at addr top thread seg lo hi ptr mem
  change pc = Opcode.target 0 at addr
  rw [Opcode.constant_targets.1] at addr
  subst pc out tls
  have data := returnedFrame h
  have ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have kept := handlerMemory_kept free data.kept data.engine (r 5) ra 0
  have image := code.dispatch.after kept
  have start := handlerEmpty h clear ra 0
  obtain ⟨_, ⟨pc, a, f, heap, tls⟩, pre, dest, sp', _, g, segment, l, u, array, v, one, same⟩ :=
    skipGrowth (f := flags) (fs := fs) image.1 image.2.1 data.engine.1.2.1 ptr start
  dsimp only at dest sp' g segment l u array v one same
  subst pc heap tls
  have slot : UserSpan p.writable main 24 := by
    simpa [UserSpan] using items.2.1.field 0 24 (by decide)
  obtain ⟨_, ⟨pc, b, fl, out, tls⟩, push, back, rsp, _, g', seg', l', u', endMem⟩ :=
    pushZero (f := f) (fs := fs) image.1 image.2.1 (data.engine.apart image.2.2.1)
      (itemApart items image.2.2.1) data.engine.2.1 slot (data.engine.apart env.protectedFlag)
      (itemApart items env.protectedFlag) env.flag (env.after kept).disabled v array one
  dsimp only at back rsp g' seg' l' u' endMem
  subst pc out tls
  have frame := afterZero_kept h free ra
  obtain ⟨base, link, bp, caller⟩ := afterZero_links clear item s.mem (r 5) ra
  obtain ⟨_, ⟨pc, c, f', heap, tls⟩, run, _, ret, next, pos, _, tg, seg, low, high, mem,
    nil, zero⟩ :=
    leaveZero (f := fl) (fs := fs) (code.dispatch.after frame).1 image.2.1 read
      (rsp.trans (sp'.trans top)) base link
  dsimp only at next pos tg seg low high mem nil zero
  subst pc heap tls
  obtain ⟨before, res, finish, decode, last, final, stack, saved, thread', segment, l₂, u₂,
    same, err, value⟩ :=
    leaveOpcode (f := f') (fs := fs) (code.execute.after frame).1 code.execute.2.1
      read pos bp caller
  have trace := pre.trans (push.trans ((run.tail ret).trans finish))
  have fields := afterZero_fields h clear ra
  refine ⟨before, res, trace, decode, last, final, stack, saved, ?_, segment, ?_, ?_,
    err.trans nil, value.trans zero, same, ?_⟩
  · exact thread'.trans (tg.trans (g'.trans (g.trans thread)))
  · exact l₂.trans (low.trans (l'.trans (l.trans lo)))
  · exact u₂.trans (high.trans (u'.trans (u.trans hi)))
  rw [same]
  exact ⟨fields.1, fields.2, frame⟩

/-- With an empty unlocking script, the first OP_0 of a bounded
width-one locking script returns to Step with one nil item. -/
theorem firstZero (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (size : r 3 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000)
    (zero : pk[0] = 0) (ra : Word) :
    CheckedArrives p (invoke s ra) (AfterZero live m s.mem old fs vm main (r 5) ra (r 14)) := by
  obtain ⟨initial, t, run, req⟩ := firstHandler ret env images ctx code stack free apart
    size pos limit (by rw [zero]; decide) ra
  rw [zero] at req
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, v, back, _, endStep, result⟩ := req.zero success env code free clear item
    (region ctx.access.layout.read env.read)
  exact ⟨initial, v, run.trans (back.tail endStep), result⟩

end BtcLean.Impl.ISA.X86.Execute
