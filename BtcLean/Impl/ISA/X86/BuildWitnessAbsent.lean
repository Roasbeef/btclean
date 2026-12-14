import BtcLean.Impl.ISA.X86.BuildWitnessMiss

/-!
  # The empty witness return on x86-64

  The linked recognizer returns false on the locking script,
  and the clear script-hash marker rules out a nested program.
  A zero witness length therefore skips conversion and returns
  the nil error interface through the constructor's call link.

  Checked claims:
  * The linked witness builder retires both the nested RET and
    its own RET without calling the runtime.
  * The full trace preserves all reads outside the helper's frame.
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

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- After a negative recognition result the linked method returns
a nil error on a clear marker and zero witness presence byte. -/
theorem leaveAbsent
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161)
    (stack : r 4 = sp + 8) (no : r 0 = 0) (engine : readLE m (sp + 104) 8 = vm)
    (marker : UserSpan p.readable (vm + 82) 1) (plain : readLE m (vm + 82) 1 = 0)
    (empty : readLE m (sp + 160) 1 = 0) (saved : readLE m (sp + 88) 8 = bp)
    (dest : readLE m (sp + 96) 8 = btcdAMD64NewEngineBase + 1707) :
    RunToRet (some p) ⟨btcdAMD64BuildWitnessProgramBase + 84, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1707 ∧ t.regs 4 = sp + 104 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.mem = m) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64BuildWitnessProgramBase
        btcdAMD64BuildWitnessProgram.size) := Need.some.mpr ex
  x86_block mapped
  rw [no, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  erw [engine]
  refine ⟨Spend.xSlot read (by decide), marker, ?_⟩
  rw [plain, ite_eq_left (by decide)]
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  erw [empty]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  have target : (readLE m (sp + 96) 8).toNat < 2 ^ 47 := by rw [dest]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, dest, rfl, saved⟩

/-- On an unmarked engine with no witness program, a zero witness
presence byte returns nil to NewEngine. The checked trace reads
the pointed-to script and changes only the helper frame. -/
theorem returns_absent (pc : s.pc = btcdAMD64BuildWitnessProgramBase)
    (stack : s.regs 4 = sp) (dest : readLE s.mem sp 8 = btcdAMD64NewEngineBase + 1707)
    (engine : s.regs 0 = vm) (ptr : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (bound : bytes.length < 2 ^ 64) (absent : Script.witnessProgram? bytes = none)
    (plain : readLE s.mem (vm + 82) 1 = 0) (empty : (s.regs 10).truncate 8 = 0)
    (build : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram s.mem)
    (method : UserSpan p.executable btcdAMD64BuildWitnessProgramBase
      btcdAMD64BuildWitnessProgram.size)
    (check : Mapped btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram s.mem)
    (test : UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < sp.toNat)
    (marker : UserSpan p.readable (vm + 82) 1) (safe : DisjointRead (frame sp) 161 (vm + 82) 1)
    (script : UserSpan p.readable data bytes.length)
    (outside : DisjointRead (frame sp) 161 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (data + word i) = bytes[i].toBitVec) :
    Returns p s (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1707 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = s.regs 5 ∧
      t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧
      t.regs 47 = s.regs 47 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ Framed s.mem t.mem (frame sp) 161) := by
  have start := callCheckWith (fs := s.fsBase) (f := s.flags) build method write
    (stack.trans (link sp).symm) guard (by rw [link]; exact room) empty
  have same : (⟨btcdAMD64BuildWitnessProgramBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s :=
    by rw [← pc]
  rw [same] at start
  obtain ⟨_, entry, first, call⟩ := start
  obtain ⟨before, ⟨addr, rs, flags, heap, tls⟩, run, _, ret, atCall, top, thread, seg, low, high,
    no, keep, base, saved, recv, zero⟩ := call.miss (start := s) check test read write
      script outside contents engine ptr len bound absent
  dsimp only at atCall top thread seg low high no keep base saved recv zero
  subst addr tls
  have image := keep.mapped (textAway write method) build
  obtain ⟨last, t, steps, decoded, back, target, rsp, bp, g, fs, lo, hi, nil, data, mem⟩ :=
    leaveAbsent (fs := s.fsBase) (f := flags) image method read top no recv marker
      ((keep _ _ safe).trans plain) zero base (saved.trans (by rw [link]; exact dest))
  have restore : frame sp + 104 = sp + 8 :=
    (BitVec.add_assoc (frame sp) 96 8).symm.trans (congrArg (· + 8) (link sp))
  exact ⟨last, t, (first.trans (run.tail ret)).trans steps, decoded, back, target,
    rsp.trans restore, bp, g.trans thread, fs, lo.trans low, hi.trans high, nil, data,
    by rw [mem]; exact keep⟩

end BtcLean.Impl.ISA.X86.BuildWitness
