import BtcLean.Impl.ISA.X86.EngineWitnessAccess

/-!
  # Returning an unexpected witness error from x86-64 NewEngine

  The nonnil error from buildWitnessProgram selects the constructor's
  early return. The copied error lies outside the helper and
  constructor frames. The epilogue forwards
  the error unchanged without initializing a tokenizer.

  Checked claims:
  * The error branch retires the constructor's RET with a nil engine,
    the original caller state and the same error interface.
  * The linked witness helper's result gives error 63 in storage
    outside the constructor frame and preserves the caller's live reads.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.X86.BuildWitness (frame)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap model : Memory} {r : Nat → Word}
  {sp fs vm pair script len cap ra bp : Word} {f : Flags} {n : Nat} {s t : State}

/-- At the actual continuation, a nonnil error skips the tokenizer,
moves the two interface words to RBX and RCX and returns a nil engine. -/
theorem rejectWitness (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296) (stack : r 4 = sp + 8) (bad : r 0 ≠ 0)
    (saved : readLE m (sp + 192) 8 = bp)
    (address : readLE m (sp + 200) 8 = ra) (canonical : ra.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64NewEngineBase + 1707, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = 0 ∧ t.regs 3 = r 0 ∧ t.regs 1 = r 3) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [ite_eq_left (by rwa [Bool.not_eq_true', beq_eq_false_iff_ne])]
  x86_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  have target : (readLE m (sp + 200) 8).toNat < 2 ^ 47 := by rwa [address]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, address, rfl, saved⟩

private theorem boxOutside {a : Word} (low : DisjointRead (frame sp) 296 a 24)
    (high : DisjointRead (sp + 72) 224 a 24) : DisjointRead sp 296 a 24 := by
  apply DisjointRead.flip
  intro i hi
  by_cases small : i < 72
  · have safe := low.flip (96 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,
      show frame sp + 96#64 = sp from BuildWitness.link sp] at safe
    exact safe
  have safe := high.flip (i - 72) (by omega)
  rw [BitVec.add_assoc] at safe
  change _ ≤ (sp + (BitVec.ofNat 64 72 + _) - a).toNat at safe
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : 72 ≤ i)] at safe
  exact safe

private theorem older {off : Word} (far : 65 ≤ off.toNat) (fits : off.toNat + 8 ≤ 296) :
    DisjointRead (frame sp) 161 (sp + off) 8 := by
  intro j hj
  rw [BitVec.add_assoc, show sp + (off + BitVec.ofNat 64 j) =
      frame sp + (96 + (off + BitVec.ofNat 64 j)) by
        rw [← BitVec.add_assoc (frame sp), BuildWitness.link],
    BitVec.add_comm (frame sp),
    BitVec.add_sub_cancel, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 161 ≤ (96 + ((off.toNat + j % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64
  omega

/-- The restored caller receives a nil engine and the nonnil boxed
error 63, so every possible Execute continuation is skipped. -/
def WitnessRejected (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (sp fs : Word) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 1) 24 ∧
  Spend.ErrorAt t.mem (t.regs 1) 63 0xad21c8 40 ∧ Preserved live sp 296 m t.mem ∧
  ∀ execute : Word → Bool, (if t.regs 3 = 0 then execute (t.regs 0) else false) = false

/-- The helper result at the actual CALL site preserves both caller
words and returns the same error through the constructor epilogue. -/
theorem WitnessCall.reject (call : WitnessCall sp fs vm r script len cap n s)
    (data : FrameData p live sp vm pair m r script len cap model s.mem)
    (env : Setup p live sp m) (free : StackClearAt true live sp)
    (stack : r 4 = sp + 200) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (ret : BuildWitness.Returned p (witnessLive live sp) sp s t) :
    Returns p t (WitnessRejected live m r sp fs) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨dest, top, _, thread, segment, lo, hi, itab, nonzero, table, fields, keep,
    safe, storage⟩ := ret
  dsimp only at dest top thread segment lo hi itab nonzero table fields keep safe storage
  subst pc
  have after : Preserved live sp 296 s.mem out := fun a k h sep =>
    keep _ _ (witnessSpan sp h) (free a k h sep).clear.witness
  have stable := data.kept.trans after
  have saved : Span live (sp + 192) 8 := by
    simpa [BitVec.add_assoc] using env.frame.field 120 8 (by decide)
  have link : Span live (sp + 200) 8 := by
    simpa [BitVec.add_assoc] using env.frame.field 128 8 (by decide)
  have bp := (keep _ _ (witnessSpan sp saved) (older (by decide) (by decide))).trans data.saved.bp
  have ra : readLE out (sp + 200) 8 = readLE m (r 4) 8 := by
    rw [stack]
    exact (keep _ _ (witnessSpan sp link) (older (by decide) (by decide))).trans data.saved.link
  have image := (env.after stable).engine
  obtain ⟨before, t, path, dec, step, addr, rsp, base, g, seg, l, h, mem, nil, ty, ptr⟩ :=
    rejectWitness (f := flags) (fs := tls) image.1 image.2.1 env.read top
      (by rw [itab]; decide) bp ra canonical
  refine ⟨before, t, path, dec, step, ?_⟩
  unfold WitnessRejected
  rw [mem, ty, ptr, itab]
  exact ⟨addr, by rw [stack, BitVec.add_assoc]; exact rsp, base,
    g.trans (thread.trans call.2.2.2.1), seg.trans (segment.trans call.2.2.2.2.1),
    l.trans lo, h.trans hi, nil, rfl, nonzero, table,
    boxOutside safe (storage.apart (witnessSpan sp env.frame)), fields,
    stable, fun _ => ite_eq_right (by decide)⟩

end BtcLean.Impl.ISA.X86.NewEngine
