import BtcLean.Impl.ISA.X86.ExecuteSaved

/-!
  # Repeating Step on the current x86-64 script

  A cursor before the end skips script completion. The linked
  Step epilogue returns false and no error to the execution loop,
  which reloads the receiver and calls Step again.

  Checked claims:
  * Step increments the opcode index and leaves the script index alone.
  * The return restores the loop frame, goroutine and zero vector.
  * The next Step receives the original engine and the same return link.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs vm : Word} {f : Flags}
  {i n : Nat} {ordinal : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- With no tokenizer error and more bytes to read, Step increments
the opcode index and branches directly to the continuing epilogue. -/
theorem moreBytes (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (ptr : r 0 = vm) (idx : readLE m (vm + 160) 8 = ordinal)
    (nil : readLE m (vm + 248) 8 = 0)
    (cursor : signed32 (readLE m (vm + 204) 4) = i)
    (size : readLE m (vm + 184) 8 = BitVec.ofNat 64 n)
    (more : i < n) (limit : n ≤ 10000) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 376, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 1765 ∧ t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = storeLE 8 m (vm + 160) (ordinal + 1)) := by
  have active : signed32 (readLE m (vm + 204) 4) < signed32 (BitVec.ofNat 64 n) := by
    rw [cursor, signed32, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
      ← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    omega
  unfold signed32 at active
  x86_block mapped
  simp only [zeroAdd, ptr, idx]
  refine ⟨⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide)⟩, ?_⟩
  have image := mapped.afterStore 8 (ordinal + 1) (safe.storeField 160 8 (by decide))
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, DisjointRead.read_field, nil]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, DisjointRead.read_field, size]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (decide_eq_true active)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The continuing epilogue returns false and a nil error interface
to the linked loop and restores its frame and stack pointers. -/
theorem leaveMore (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 128)
    (saved : readLE m (sp + 368) 8 = sp + 400)
    (link : readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31) :
    RunToRet (some p) ⟨btcdAMD64EngineStepBase + 1765, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase + 31 ∧ t.regs 4 = sp + 384 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 376) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- From the opcode-index update, the checked Step path retires
a near return to the linked execution loop. -/
theorem returnMore (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (frame : UserSpan p.readable sp 440) (apart : DisjointRead sp 440 vm 440)
    (top : r 4 = sp + 128) (base : readLE m (sp + 368) 8 = sp + 400)
    (link : readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31)
    (ptr : r 0 = vm) (idx : readLE m (vm + 160) 8 = ordinal)
    (nil : readLE m (vm + 248) 8 = 0)
    (cursor : signed32 (readLE m (vm + 204) 4) = i)
    (size : readLE m (vm + 184) 8 = BitVec.ofNat 64 n)
    (more : i < n) (limit : n ≤ 10000) :
    Returns p ⟨btcdAMD64EngineStepBase + 376, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase + 31 ∧ t.regs 4 = sp + 384 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = storeLE 8 m (vm + 160) (ordinal + 1) ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  obtain ⟨_, ⟨pc, rs, flags, out, tls⟩, run, dest, stack, thread, seg, lo, hi, mem⟩ :=
    moreBytes (f := f) (fs := fs) mapped ex safe read write ptr idx nil cursor size more limit
  dsimp only at dest stack thread seg lo hi mem
  subst pc out tls
  have protect := apart.flip.storeField 160 8 (by decide)
  have image := mapped.afterStore 8 (ordinal + 1) (safe.storeField 160 8 (by decide))
  obtain ⟨before, t, path, ret, last, addr, rsp, bp, g, seg', l, h, result⟩ :=
    leaveMore (f := flags) (fs := fs) image ex frame (stack.trans top)
      (((protect.field 368 8 (by decide)).read_store _ _).trans base)
      (((protect.field 376 8 (by decide)).read_store _ _).trans link)
  exact ⟨before, t, run.trans path, ret, last, addr, rsp, bp, g.trans thread, seg',
    l.trans lo, h.trans hi, result⟩

/-- On false and a nil error, the loop reloads the original receiver
and saves a fresh link for a second call to Step. -/
theorem again (mapped : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop m)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (read : UserSpan p.readable sp 440) (write : UserSpan p.writable sp 440)
    (top : r 4 = sp + 384) (saved : readLE m (sp + 416#64) 8 = vm)
    (more : r 0 = 0) (nil : r 3 = 0) :
    CheckedArrives p ⟨btcdAMD64ExecuteLoopBase + 31, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase ∧ t.regs 4 = sp + 376 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.mem = storeLE 8 m (sp + 376) (btcdAMD64ExecuteLoopBase + 31)) := by
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  rw [more, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, saved]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
