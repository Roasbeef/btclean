import BtcLean.Impl.ISA.X86.ExecutePushFrame

/-!
  # The x86-64 data-push handler returns to Step

  With room in the main stack and the write barrier disabled, no
  runtime request is needed. The append changes the stack header
  and the next free slot. The two checked returns restore Step's
  frame and forward a nil error.

  Checked claims:
  * The same linked handler implements the append for all direct
    and prefixed push opcodes.
  * The returned memory has the new depth and exact payload header.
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

variable {main ptr len capacity : Word} {d slots : Nat}

/-- Step resumes with a nil error, the exact memory from the
two prologues and the append, and the payload in the new stack slot. -/
def SliceBack (m : Memory) (sp fs vm g main : Word) (d slots : Nat)
    (ptr len capacity : Word) (s : State) : Prop :=
  s.pc = btcdAMD64EngineStepBase + 331 ∧ s.regs 4 = sp + 128 ∧ s.regs 5 = sp + 368 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 0 = 0 ∧ s.regs 3 = 0 ∧
  s.mem = pushMemory m sp vm main d ptr len capacity ∧
  SliceAt s.mem (vm + 288) main (word (d + 1)) (word slots) ∧
  SliceAt s.mem (StackPush.slot main d) ptr len capacity

/-- The checked handler appends a data slice in place and returns
through the actual dispatcher and executeOpcode links to Step. -/
theorem HandlerWith.push {op : UInt8}
    (req : HandlerWith (sliceStores m sp ptr) sp fs vm g ptr len capacity op t)
    (access : StepAccess p sp vm g data bytes)
    (space : PushSpace p sp vm main data bytes.length d slots)
    (push : 1 ≤ op.toNat ∧ op.toNat ≤ 78)
    (stack : SliceAt m (vm + 288) main (word d) (word slots))
    (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode t.mem)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (method : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode t.mem)
    (code : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (link : readLE m (sp + 120) 8 = btcdAMD64EngineStepBase + 331)
    (disabled : readLE m btcdAMD64Barrier 4 = 0) :
    Returns p t (SliceBack m sp fs vm g main d slots ptr len capacity) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, engine, _, _, arg, length, cap, mem⟩ := req
  dsimp only at addr top thread seg lo hi engine arg length cap mem mapped method
  rw [pushTarget push] at addr
  change out = pushSpills m sp vm ptr len capacity at mem
  subst pc out tls
  have header := pushSpills_stack access.apart stack ptr len capacity
  have flag : readLE (pushSpills m sp vm ptr len capacity) btcdAMD64Barrier 4 = 0 :=
    (pushSpills_framed _ _ _ _ _ _ _ _ (fun i h => le_trans (by decide)
      (access.stackFlag i h))).trans disabled
  obtain ⟨_, ⟨pc, a, f, heap, tls⟩, pre, dest, sp', _, g, segment, l, u, array, v, one,
    data', size', cap', same⟩ :=
    skipSliceGrowth (f := flags) (fs := fs) mapped ex access.engine engine header
      space.room space.bound.2
  dsimp only at dest sp' g segment l u array v one data' size' cap' same
  subst pc heap tls
  have item : UserSpan p.writable (StackPush.slot main d) 24 :=
    space.items.field (24 * d) 24 space.fits
  obtain ⟨_, ⟨pc, b, fl, out, tls⟩, stores, back, rsp, _, g', seg', l', u', endMem⟩ :=
    pushSlice (f := f) (fs := fs) mapped ex (missesText space.write ex) (missesText item ex)
      space.write item space.flag (space.slotFlag.storeField (24 * d) 24 space.fits)
      access.barrier flag v array one (data'.trans arg) (size'.trans length) (cap'.trans cap)
  dsimp only at back rsp g' seg' l' u' endMem
  subst pc out tls
  have path := pre.trans stores
  obtain ⟨base, caller, bp, step⟩ :=
    pushMemory_links access.apart (space.frame.storeField (24 * d) 24 space.fits)
      link ptr len capacity
  obtain ⟨_, ⟨pc, c, f', heap, tls⟩, run, _, ret, next, pos, _, tg, seg, low, high, mem,
    nil, zero⟩ :=
    leaveSlice (f := fl) (fs := fs) (Eval.preserve path mapped ex) ex access.read
      (rsp.trans (sp'.trans top)) base caller
  dsimp only at next pos tg seg low high mem nil zero
  subst pc heap tls
  have through := path.trans (run.tail ret)
  obtain ⟨before, res, finish, decode, last, final, stack', saved, thread', segment, l₂, u₂,
    same, err, value⟩ :=
    leaveOpcode (f := f') (fs := fs) (Eval.preserve through method code) code
      access.read pos bp step
  refine ⟨before, res, through.trans finish, decode, last, final, stack', saved, ?_, segment,
    ?_, ?_, err.trans nil, value.trans zero, same, ?_⟩
  · exact thread'.trans (tg.trans (g'.trans (g.trans thread)))
  · exact l₂.trans (low.trans (l'.trans (l.trans lo)))
  · exact u₂.trans (high.trans (u'.trans (u.trans hi)))
  rw [same]
  exact StackPush.fields header (space.away.storeField (24 * d) 24 space.fits) ptr len capacity

end BtcLean.Impl.ISA.X86.Execute
