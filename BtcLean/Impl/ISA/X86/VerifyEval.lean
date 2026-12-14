import BtcLean.Impl.ISA.X86.VerifyContext

/-!
  # Both checked x86-64 EvalScript returns to VerifyScript

  The hardware pushes each link below the seventh argument. A
  successful callee pops that link and leaves the argument and
  padding in place for the caller.

  Checked claims:
  * Either empty program returns one at the corresponding decoded
    continuation. An initially empty stack stays empty.
  * The surrounding verifier retains its saved words, witness and inputs.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {s : State} {r : Nat → Word} {m : Memory}
  {base bias sp fs canary link script data : Word}

/-- The callee popped the link, leaving an empty main and backup
stack and success in RAX. The verifier's saved state is still live. -/
def Back (base sp fs canary : Word) (r : Nat → Word) (m : Memory) (link : Word)
    (t : State) : Prop :=
  t.pc = base + link ∧ t.fsBase = fs ∧ t.regs 4 = sp + 1856 ∧ t.regs 5 = sp + 2624 ∧
  t.regs 15 = r 9 ∧ t.regs 0 = 1 ∧ Preserved sp (r 9) m t.mem ∧
  Saved t.mem sp canary r ∧ Inputs t.mem sp r ∧ Stacks sp t.mem

/-- An empty script returns one at the caller's checked link with
the frame pointer and status register restored. Outside the child
frame only the execution data and optional status are changed. -/
theorem evaluateEmpty (ctx : Context p s.mem bias sp fs (r 9) canary)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r link script data s)
    (empty : EmptyScript p s.mem sp (r 9) script)
    (obj : Object data) (fits : link.toNat < part.size) :
    CheckedArrives p s (fun t =>
      t.pc = bias + coreAMD64VerifyScriptBase + link ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 1856 ∧ t.regs 5 = sp + 2624 ∧ t.regs 15 = r 9 ∧ t.regs 0 = 1 ∧
      Scan.Framed (Eval.result (r 9) (sp + data) s.mem) t.mem sp 1848) := by
  obtain ⟨pc, seg, stack, bp, err, _, prog, _, _, version, output, slot, ret⟩ := call
  rw [eval_location] at pc
  have valid := (ctx.exec.2 link.toNat fits).1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at valid
  have caller : Eval.Caller p s.mem sp fs (r 9) (s.regs 9) canary
      (bias + coreAMD64VerifyScriptBase + link) := by
    rw [output]
    exact ⟨ctx.tls, stackPrefix ctx.away.1 (by decide), outside_outputs ctx.away obj, ctx.value,
      Spend.xSlot ctx.read (by decide), outside_link ctx.status obj, ret, valid⟩
  have out : Eval.Outputs p sp (r 9) (s.regs 9) := by
    rw [output]
    exact outputs ctx.write ctx.status obj
  have ver : (s.regs 8).truncate 32 = 0 := by rw [version]; rfl
  have repr : Eval.Empty p s.mem sp (s.regs 6) := prog.symm ▸ empty.1
  have run := Eval.returns_empty (f := s.flags) ctx.warm (child_access ctx.read)
    (child_access ctx.write) ctx.aligned stack ver (Spend.xSlot ctx.read (by decide))
    slot caller repr out
  have entry : (⟨bias + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, fs⟩ : State) = s := by
    rw [← pc, ← seg]
  rw [entry] at run
  have canonical := run.pc
  obtain ⟨before, t, path, _, last, dest, same, restored, one, frame⟩ := run
  rw [output] at frame
  obtain ⟨top, _, rbp, _, _, _, r15⟩ := restored
  rw [stack, BitVec.add_assoc] at top
  exact ⟨canonical, t, path.tail last, dest, same, top, rbp.trans bp, r15.trans err, one, frame⟩

/-- An empty program returns with the verifier's selected witness intact
and both stacks empty, for either execution data object. -/
theorem evaluateSaved (ctx : Context p s.mem bias sp fs (r 9) canary)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r link script data s)
    (empty : EmptyScript p s.mem sp (r 9) script)
    (saved : Saved s.mem sp canary r) (inputs : Inputs s.mem sp r)
    (headers : Stacks sp s.mem) (obj : Object data) (fits : link.toNat < part.size) :
    CheckedArrives p s (fun t =>
      Back (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem link t ∧
      readLE t.mem (sp + 1952#64) 8 = readLE s.mem (sp + 1952#64) 8) := by
  obtain ⟨canonical, t, path, dest, same, top, bp, err, one, frame⟩ :=
    evaluateEmpty ctx call empty obj fits
  exact ⟨canonical, t, path, ⟨dest, same, top, bp, err, one,
    intact ctx.status obj frame saved inputs headers⟩, witnessAfter ctx.status obj frame⟩

/-- The actual interpreter entry and checked return agree with the
verifier's arguments and link for either execution data object. -/
theorem evaluate (ctx : Context p s.mem bias sp fs (r 9) canary)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r link script data s)
    (empty : EmptyScript p s.mem sp (r 9) script)
    (saved : Saved s.mem sp canary r) (inputs : Inputs s.mem sp r)
    (headers : Stacks sp s.mem) (obj : Object data) (fits : link.toNat < part.size) :
    CheckedArrives p s (Back (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem link) := by
  obtain ⟨valid, t, path, back, _⟩ :=
    evaluateSaved ctx call empty saved inputs headers obj fits
  exact ⟨valid, t, path, back⟩

private theorem useCall (ctx : Context p s.mem bias sp fs (r 9) canary)
    (saved : Saved s.mem sp canary r) (empty : EmptyScript p s.mem sp (r 9) script)
    (obj : Object data) (fits : link.toNat < part.size)
    (start : CheckedArrives p s (fun t =>
      EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r link script data t ∧
      Scan.Framed s.mem t.mem sp 2568 ∧ Stacks sp t.mem ∧ Inputs t.mem sp r)) :
    CheckedArrives p s (Back (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem link) := by
  obtain ⟨canonical, t, setup, args, frame, headers, inputs⟩ := start
  have kept : Preserved sp (r 9) s.mem t.mem := Preserved.ofFrame frame (by decide)
  obtain ⟨_, u, path, dest, seg, top, bp, status, one, same, intact⟩ :=
    evaluate (ctx.after setup kept) args (empty.after kept) (saved.after frame)
      inputs headers obj fits
  exact ⟨canonical, u, setup.trans path, dest, seg, top, bp, status, one, kept.trans same, intact⟩

/-- The input script call returns to verifier offset 324 with empty vectors. -/
theorem runSig (ctx : Context p s.mem bias sp fs (r 9) canary)
    (pc : s.pc = bias + coreAMD64VerifyScriptBase + 163) (seg : s.fsBase = fs)
    (live : Live sp (r 9) s.regs) (saved : Saved s.mem sp canary r)
    (inputs : Inputs s.mem sp r) (empty : EmptyScript p s.mem sp (r 9) (r 7)) :
    CheckedArrives p s (Back (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem 324) := by
  apply useCall (data := 2176) ctx saved empty (.inl rfl) (by decide +kernel)
  have entry : (⟨bias + coreAMD64VerifyScriptBase + 163, s.regs, s.flags, s.mem, fs⟩ : State) =
      s := by rw [← pc, ← seg]
  rw [← entry]
  exact first ctx.text ctx.safe ctx.read ctx.write ctx.aligned live inputs ctx.target ctx.exec

/-- The spent output call returns to verifier offset 523 with empty vectors. -/
theorem runPk (ctx : Context p s.mem bias sp fs (r 9) canary)
    (pc : s.pc = bias + coreAMD64VerifyScriptBase + 408) (seg : s.fsBase = fs)
    (live : Live sp (r 9) s.regs) (saved : Saved s.mem sp canary r)
    (inputs : Inputs s.mem sp r) (headers : Stacks sp s.mem)
    (empty : EmptyScript p s.mem sp (r 9) (r 6)) :
    CheckedArrives p s (Back (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem 523) := by
  apply useCall (data := 2304) ctx saved empty (.inr rfl) (by decide +kernel)
  have entry : (⟨bias + coreAMD64VerifyScriptBase + 408, s.regs, s.flags, s.mem, fs⟩ : State) =
      s := by rw [← pc, ← seg]
  rw [← entry]
  exact second ctx.text ctx.safe ctx.read ctx.write live inputs headers ctx.target ctx.exec

end BtcLean.Impl.ISA.X86.Verify
