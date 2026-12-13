import BtcLean.Impl.ISA.X86.VerifyEmpty

/-!
  # Entering the x86-64 locking script with an empty unlocking script

  The verifier selects a witness before the first interpreter call,
  saves the P2SH bit after that call and optionally copies the empty
  stack. Both setup blocks preserve the selected witness.

  Checked claims:
  * The empty unlocking script returns success at the linked address.
  * The locking call receives the main stack and full flags. The verifier
    retains its empty backup, selected witness and saved P2SH bit.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias sp fs canary : Word}

/-- On return from the input interpreter, both empty vectors and the
original witness selection are available at verifier offset 324. -/
theorem unlock (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632) (off : r 1 &&& 32 = 0)
    (sig : EmptyScript p m sp (r 9) (r 7)) :
    CheckedArrives p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ (fun t =>
      Back (bias + coreAMD64VerifyScriptBase) sp fs canary r m 324 t ∧
      readLE t.mem (sp + 1952#64) 8 = witness (bias + coreAMD64VerifyScriptBase) (r 2)) := by
  unfold WitnessReady at warm
  rw [← (locations bias).1] at warm
  obtain ⟨guard, set, sep⟩ := warm
  obtain ⟨valid, ⟨pc, regs, fl, heap, seg⟩, path, dest, live, thread, keep, saved, inputs, ptr⟩ :=
    enter (f := f) ctx.text ctx.safe ctx.read ctx.write stack ctx.tls ctx.away.1
      ctx.value guard set sep ctx.status off ctx.exec
  dsimp only at dest live thread keep saved inputs ptr
  subst pc seg
  have now := ctx.after path keep
  obtain ⟨_, t, setup, args, frame, same, vectors, passed⟩ :=
    firstSaved (fs := fs) (f := fl) now.text now.safe now.read now.write
      now.aligned live inputs now.target now.exec
  have start := path.trans setup
  have kept := keep.trans (Preserved.ofFrame frame (by decide))
  obtain ⟨_, u, run, ⟨loc, tls, top, bp, err, yes, after, rest⟩, witnessEq⟩ :=
    evaluateSaved (ctx.after start kept) args (sig.after kept) (saved.after frame)
      passed vectors (.inl rfl) (by decide +kernel)
  exact ⟨valid, u, start.trans run,
    ⟨loc, tls, top, bp, err, yes, kept.trans after, rest⟩, witnessEq.trans (same.trans ptr)⟩

/-- The caller has saved both script inputs, checker, witness and flags.
The current script stack and its P2SH copy are still empty. -/
def LockingCall (base sp fs canary : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  EvalCall base sp fs r 523 (r 6) 2304 t ∧ Preserved sp (r 9) m t.mem ∧
  Saved t.mem sp canary r ∧ Inputs t.mem sp r ∧ Stacks sp t.mem ∧
  readLE t.mem (sp + 1952#64) 8 = witness base (r 2) ∧
  (readLE t.mem (sp + 1896#64) 4).truncate 32 = (r 1).truncate 32 &&& 1

/-- From verifier entry, the linked first call and optional empty copy
lead to the linked locking interpreter entry with the original flags
and the selected witness. The locking script may be nonempty. -/
theorem reachPk (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632) (off : r 1 &&& 32 = 0)
    (sig : EmptyScript p m sp (r 9) (r 7)) :
    CheckedArrives p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩
      (LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m) := by
  obtain ⟨valid, ⟨pc, regs, fl, heap, seg⟩, path,
      ⟨dest, thread, top, bp, err, yes, keep, saved, inputs, headers⟩, ptr⟩ :=
    unlock (f := f) ctx warm stack off sig
  dsimp only at dest thread top bp err yes keep saved inputs headers ptr
  subst pc seg
  have now := ctx.after path keep
  obtain ⟨_, ⟨pc, rs, g, out, tls⟩, checked, whereTo, thread, live, frame, args, vectors,
      same, flag⟩ :=
    copySaved (fs := fs) (f := fl) now.text now.safe now.read now.write top bp err yes
      inputs headers now.exec
  dsimp only at whereTo thread live frame args vectors same flag
  subst pc tls
  have copied := path.trans checked
  have kept := keep.trans (Preserved.ofFrame frame (by decide))
  have next := ctx.after copied kept
  obtain ⟨_, t, setup, call, spill, witnessEq, bit, empty, fields⟩ :=
    secondSaved (fs := fs) (f := g) next.text next.safe next.read next.write live args vectors
      next.target next.exec
  refine ⟨valid, t, copied.trans setup, call, kept.trans (Preserved.ofFrame spill (by decide)),
    (saved.after frame).after spill, fields, empty, witnessEq.trans (same.trans ptr), ?_⟩
  rw [bit, flag]

end BtcLean.Impl.ISA.X86.Verify
