import BtcLean.Impl.ISA.X86.BuildWitnessCheck
import BtcLean.Impl.ISA.X86.BuildWitnessBox

/-!
  # The x86-64 unexpected witness return

  The locking script has no witness program. IsWitnessProgram
  returns false, and the clear P2SH marker rules out a nested
  witness program. A nonempty witness selects the linked error
  path before either script can run.

  Checked claims:
  * The exact locking slice reaches the nested recognizer, whose
    checked return delivers false to buildWitnessProgram.
  * One mapped conversion copies the linked error 63. The helper
    retires its RET into NewEngine with the nonnil error interface.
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

/-- IsWitnessProgram returns false on the locking bytes, preserving
the receiver, witness byte and return slots in the calling frame. -/
theorem ToCheck.miss {start : State}
    (call : ToCheck start.mem (frame sp) start.fsBase start.regs s)
    (env : Setup p protect start.mem sp (start.regs 14) vm data bytes)
    (engine : start.regs 0 = vm) (ptr : start.regs 6 = data)
    (len : start.regs 8 = word bytes.length) (bound : bytes.length < 2 ^ 64)
    (absent : Script.witnessProgram? bytes = none) :
    Returns p s (fun t =>
      t.pc = btcdAMD64BuildWitnessProgramBase + 84 ∧ t.regs 4 = frame sp + 8 ∧
      t.regs 14 = start.regs 14 ∧ t.fsBase = start.fsBase ∧
      t.regs 46 = start.regs 46 ∧ t.regs 47 = start.regs 47 ∧ t.regs 0 = 0 ∧
      Framed start.mem t.mem (frame sp) 161 ∧ readLE t.mem (frame sp + 88) 8 = start.regs 5 ∧
      readLE t.mem (frame sp + 96) 8 = readLE start.mem (frame sp + 96) 8 ∧
      readLE t.mem (frame sp + 104) 8 = vm ∧ readLE t.mem (frame sp + 160) 1 = 1) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := s
  obtain ⟨addr, top, _, thread, seg, lo, hi, arg, size, _, keep, dest, base, saved,
    recv, witness⟩ := call
  dsimp only at addr top thread seg lo hi arg size keep dest base saved recv witness
  subst pc tls
  have clear := textAway env.write env.test
  obtain ⟨before, t, trace, ret, last, pc, rsp, _, g, fs, l, h, no, mem⟩ :=
    returns_none (f := flags) (fs := start.fsBase) (keep.mapped clear env.check) env.test
      (clear.storeField 8 8 (by decide)) (env.write.field 8 8 (by decide)) top
      (by simpa using env.read.field 0 8 (by decide)) (by rw [dest]; decide)
      (arg.trans ptr) (size.trans len) bound env.script (env.outside.storeField 8 8 (by decide))
      (fun i hi => (keep.byte env.outside hi).trans (env.contents i hi)) absent
  refine ⟨before, t, trace, ret, last, pc.trans dest, rsp, g.trans thread, fs,
    l.trans lo, h.trans hi, no, ?_⟩
  rw [mem]
  refine ⟨Framed.write (by decide) keep, ?_⟩
  simp (disch := decide) only [DisjointRead.read_field, base, saved, recv, engine, witness,
    and_self]

/-- A non-witness locking script, clear P2SH marker and nonempty
witness return a boxed ErrWitnessUnexpected through the checked
NewEngine link. Only the reached conversion needs a runtime reply. -/
theorem returns_unexpected (env : Setup p protect s.mem sp (s.regs 14) vm data bytes)
    (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = btcdAMD64NewEngineBase + 1707)
    (engine : s.regs 0 = vm) (ptr : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (bound : bytes.length < 2 ^ 64) (absent : Script.witnessProgram? bytes = none)
    (plain : readLE s.mem (vm + 82) 1 = 0) (witness : (s.regs 10).truncate 8 = 1)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (runtime : NewEngine.Runtime p respond protect s) :
    ∃ t, ViaBuild p protect respond s t ∧ Returned p protect sp s t := by
  have start := callCheck (fs := s.fsBase) (f := s.flags) env.build env.method env.write
    (stack.trans (link sp).symm) env.guard (by rw [link]; exact env.room) witness
  have same : (⟨btcdAMD64BuildWitnessProgramBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s :=
    by rw [← pc]
  rw [same] at start
  obtain ⟨_, entry, first, call⟩ := start
  obtain ⟨before, ⟨addr, rs, flags, heap, tls⟩, run, _, ret, atCall, top, thread, seg, low, high,
    no, keep, base, saved, recv, present⟩ := call.miss (start := s) env engine ptr len bound absent
  dsimp only at atCall top thread seg low high no keep base saved recv present
  subst addr tls
  have image := keep.mapped (textAway env.write env.method) env.build
  obtain ⟨_, box, path, req⟩ := request (fs := s.fsBase) (f := flags) image env.method
    env.read env.write top no recv env.marker ((keep _ _ env.safe).trans plain) present
    (low.trans lo) (high.trans hi)
  rw [thread] at req
  exact req.finish env runtime ((first.trans (run.tail ret)).trans path) keep base
    (saved.trans (by rw [link]; exact dest))

end BtcLean.Impl.ISA.X86.BuildWitness
