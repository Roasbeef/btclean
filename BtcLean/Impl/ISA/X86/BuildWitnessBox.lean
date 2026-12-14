import BtcLean.Impl.ISA.X86.BuildWitnessRequest

/-!
  # The checked return of the unexpected witness error on x86-64

  The only external step copies a 24-byte error into fresh storage.
  The helper then returns that copy and the linked error interface
  through the saved NewEngine return address.

  Checked claims:
  * The conversion consumes the actual pushed link and source error.
  * The linked RET restores the stack and base pointer, retaining
    the converted error and all protected reads outside the frame.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory} {bytes : List UInt8}
  {sp vm data bp g fs : Word} {s t : State} {protect : Word → Prop}
  {respond : State → Option State}

/-- From the conversion response the linked epilogue returns the
copied data pointer, restores the saved base pointer and pops the
NewEngine link. -/
theorem leave (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (stack : r 4 = sp + 8)
    (saved : readLE m (sp + 88) 8 = bp)
    (dest : readLE m (sp + 96) 8 = btcdAMD64NewEngineBase + 1707) :
    RunToRet (some p) ⟨btcdAMD64BuildWitnessProgramBase + 565, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1707 ∧ t.regs 4 = sp + 104 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = r 0 ∧ t.mem = m) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64BuildWitnessProgramBase
        btcdAMD64BuildWitnessProgram.size) := Need.some.mpr ex
  x86_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  have target : (readLE m (sp + 96) 8).toNat < 2 ^ 47 := by rw [dest]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, dest, rfl, saved⟩

/-- A reached conversion request returns through the helper's
actual RET with a copy of the same three-word error and all
protected reads outside the frame preserved. -/
theorem Request.finish {call : State}
    (req : Request heap (frame sp) s.fsBase (s.regs 14) call)
    (env : Setup p protect s.mem sp (s.regs 14) vm data bytes)
    (runtime : NewEngine.Runtime p respond protect s)
    (run : CheckedTrace p s call)
    (framed : Framed s.mem heap (frame sp) 161)
    (base : readLE heap (frame sp + 88) 8 = s.regs 5)
    (address : readLE heap (frame sp + 96) 8 = btcdAMD64NewEngineBase + 1707) :
    ∃ t, ViaBuild p protect respond s t ∧ Returned p protect sp s t := by
  obtain ⟨pc, top, thread, seg, lo, hi, ty, arg, localFrame, dest, b, a, fields⟩ := req
  have allWrites : Framed s.mem call.mem (frame sp) 161 :=
    fun x n gap => (localFrame _ _ gap).trans (framed x n gap)
  have mapped := allWrites.mapped (textAway env.write env.convert) env.box
  have read : UserSpan p.readable (call.regs 3) 24 := by
    rw [arg]
    exact Spend.xSlot env.read (by decide)
  have slot : UserSpan p.readable (call.regs 4) 8 := by
    rw [top]
    simpa using env.read.field 0 8 (by decide)
  obtain ⟨back, reply, abi, copy⟩ := runtime call run pc mapped ty read slot lo hi
  rw [← top] at dest
  rw [← arg] at fields
  have value := copy.fields fields
  have path : Execute.ViaConversion p protect respond (btcdAMD64BuildWitnessProgramBase + 565)
      63 0xad21c8 40 s back :=
    ⟨call, back, run, pc, mapped, env.convert, dest, slot, ty, read, fields,
      reply, abi, copy, .refl⟩
  obtain ⟨addr, stack, _, g, tls, low, high, keep⟩ := abi
  rw [dest] at addr
  rw [top] at stack
  have image := keep.mapped env.code (allWrites.mapped (textAway env.write env.method) env.build)
  have oldBp := keep.read (env.saved.field 0 8 (by decide))
  have oldLink := keep.read (env.saved.field 8 8 (by decide))
  rw [BitVec.add_zero] at oldBp
  rw [BitVec.add_assoc] at oldLink
  have leaveRun := leave (f := back.flags) (fs := back.fsBase) image env.method env.read stack
    (oldBp.trans (b.trans base)) (oldLink.trans (a.trans address))
  have same :
      (⟨btcdAMD64BuildWitnessProgramBase + 565, back.regs, back.flags, back.mem, back.fsBase⟩ :
        State) = back := by rw [← addr]
  rw [same] at leaveRun
  obtain ⟨before, t, trace, ret, last, pc', rsp, rbp, g', fs', l, h, err, obj, mem⟩ := leaveRun
  have restore : frame sp + 104 = sp + 8 := by
    exact (BitVec.add_assoc (frame sp) 96 8).symm.trans (congrArg (· + 8) (link sp))
  refine ⟨t, ⟨before, path.append trace, ret, last⟩, pc', rsp.trans restore, rbp,
    g'.trans (g.trans thread), fs'.trans (tls.trans seg), l.trans (low.trans lo),
    h.trans (high.trans hi), err, ?_⟩
  rw [mem, obj]
  have clear := copy.2.2.1
  rw [top] at clear
  exact ⟨copy.1.1, keep.mapped env.itab (allWrites.mapped env.tableAway env.table), value,
    fun x n alive gap => (keep.read alive).trans (allWrites x n gap), clear, copy.1⟩

end BtcLean.Impl.ISA.X86.BuildWitness
