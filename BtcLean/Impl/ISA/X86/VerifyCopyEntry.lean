import BtcLean.Impl.ISA.X86.VerifyNumeric

/-!
  # The unlocking call before saving a nonempty x86-64 stack

  The verifier creates an empty stack before reading the unlocking
  script. At the linked call the selected witness and the inputs
  saved at verifier entry are still available in the caller frame.

  Checked claims:
  * With SIGPUSHONLY off the verifier reaches the first interpreter
    call, passing the original unlocking script and the full flags.
  * The original operator new bytes are mapped at the relative
    target shared by the push and saved stack allocation requests.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias sp low fs canary : Word} {live : Word → Prop} {n : Nat}

/-- The first interpreter receives the unlocking script and empty
main stack. The verifier retains the empty backup, live caller slots
and selected witness. -/
def UnlockingCall (base sp fs canary : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  EvalCall base sp fs r 324 (r 7) 2176 t ∧ Preserved sp (r 9) m t.mem ∧
    Saved t.mem sp canary r ∧ Inputs t.mem sp r ∧ Stacks sp t.mem ∧
    readLE t.mem (sp + 1952#64) 8 = witness base (r 2)

/-- The verifier initializes its empty stacks and reaches the first
interpreter call with the selected witness and original script. -/
theorem reachUnlocking (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632) (off : r 1 &&& 32 = 0) :
    CheckedArrives p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩
      (UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m) := by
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
  exact ⟨valid, t, path.trans setup, args, keep.trans (Preserved.ofFrame frame (by decide)),
    saved.after frame, passed, vectors, same.trans ptr⟩

/-- The insertion helper and the verifier target the same executable
operator new. The pushed helper link cannot overlap that image. -/
theorem PushInputs.allocator
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n) :
    Mapped (bias + coreAMD64VerifyScriptBase + 0x2cf370) coreAMD64OperatorNew m ∧
    UserSpan p.executable (bias + coreAMD64VerifyScriptBase + 0x2cf370)
      coreAMD64OperatorNew.size ∧
    Span live (bias + coreAMD64VerifyScriptBase + 0x2cf370) coreAMD64OperatorNew.size := by
  have target : bias + coreAMD64VerifyScriptBase + 0x2cf370 =
      bias + coreAMD64EvalScriptBase + 1094 + -0x1f76 + 0x2d7bf0 := by
    simp only [BitVec.add_assoc]
    rfl
  rw [target]
  have write : UserSpan p.writable (low + 128#64) 8 := by
    have slot := num.write
    rw [num.depth, BitVec.sub_eq_add_neg, BitVec.add_assoc] at slot
    exact slot
  refine ⟨?_, num.move.entry, num.move.alloc.span⟩
  intro i hi
  have same := write.store (p.protectedCode _ (num.move.entry.2 i hi).2)
    m (bias + coreAMD64EvalScriptBase + 1094 + 1174)
  exact same.symm.trans (num.move.alloc.mapped i hi)

end BtcLean.Impl.ISA.X86.Verify
