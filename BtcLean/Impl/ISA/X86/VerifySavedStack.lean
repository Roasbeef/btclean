import BtcLean.Impl.ISA.X86.VerifySavedFields

/-!
  # The x86-64 locking call with a saved numeric stack

  A linked CALL initializes the second execution record and passes
  the main stack to the interpreter. Its distinct saved copy and
  both representations of the number remain available.

  Checked claims:
  * The second interpreter receives the original locking script pointer,
    checker, full flags and main stack, with the P2SH bit set.
  * Both stack objects retain the number pushed by scriptSig.
    The selected witness pointer and the caller's live reads are intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both Success)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias sp low fs canary buf src dst ptr : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State} {s t u : State}

/-- The linked locking call with the preexisting numeric stack and
its separately allocated copy. -/
def SavedCall (live : Word → Prop) (base sp low fs canary : Word) (r : Nat → Word)
    (m : Memory) (buf src dst ptr : Word) (n : Nat) (v : State) : Prop :=
  EvalCall base sp fs r 523 (r 6) 2304 v ∧ Saved v.mem sp canary r ∧ Inputs v.mem sp r ∧
    readLE v.mem (sp + 1952#64) 8 = witness base (r 2) ∧
    (readLE v.mem (sp + 1896#64) 4).truncate 32 = 1 ∧
    SavedNumber sp buf src dst ptr n v.mem ∧
    ∀ a k, Protected live low sp (r 9) a k → readLE v.mem a k = readLE m a k

/-- The verifier reaches the locking interpreter with the original
stack as its argument and the same positive number in its saved
copy. The caller saves, witness and protected reads survive setup. -/
theorem passSavedNumber (ctx : Context p m bias sp fs (r 9) canary)
    (pos : 0 < n) (bound : n ≤ 16) (frame : Span live sp 2640)
    (body : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (run : Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t)
    (done : Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 324)
      n buf src t)
    (fields : Unlocked live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m t)
    (via : ViaCopies p live response (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u)
    (copy : Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u) :
    CheckedArrives p u (SavedCall live (bias + coreAMD64VerifyScriptBase) sp low fs canary
      r m buf src dst ptr n) := by
  have slot := copy.slot frame
  have keep := copy.preserved
  have code := livePrefix body
  have image := keep.mapped code ctx.safe (run.mapped (Eval.preserve path ctx.text ctx.exec)
    ctx.exec code)
  obtain ⟨_, _, _, _, byte, item, _, original, _⟩ := done
  obtain ⟨_, _, vector, _, _, alloc⟩ := via
  obtain ⟨thread, error, saved, inputs, selected, main, reads⟩ := fields
  have args : Inputs u.mem sp r := by
    simp (disch := decide) only [Inputs, slot]
    exact inputs
  have caller : Saved u.mem sp canary r := by
    simp (disch := decide) only [Saved, slot]
    exact saved
  obtain ⟨pc, regs, g, heap, seg⟩ := u
  obtain ⟨loc, tls, cur, bit, first, second, orig, shadow, source, payload, _⟩ := copy
  dsimp only at loc tls cur bit first second orig shadow source payload slot keep image args caller
  rw [thread] at tls
  rw [error] at cur
  subst pc seg
  obtain ⟨valid, v, setup, call, writes, ptrEq, flag, _, front, back, passed⟩ :=
    secondWithHeaders (fs := fs) (f := g) image ctx.safe ctx.read ctx.write cur args
      ((slot _ _ (by decide) (by decide) (by decide)).trans main) first second ctx.target ctx.exec
  have region : Span live sp 2632 := by simpa using frame.field 0 2632 (by decide)
  have owned : Span (Eval.Numeric.owned live buf) sp 2632 := region.mono (fun _ h => .inl h)
  have alive : Span (sourceLive live buf src) sp 2632 := sourceSpan region
  refine ⟨valid, v, setup, call, caller.after writes, passed,
    ptrEq.trans ((slot _ _ (by decide) (by decide) (by decide)).trans selected), ?_,
    ⟨front, back, ?_, ?_⟩, ?_⟩
  · rw [flag]
    exact bit
  · exact savedPayload writes original pos bound orig source
      (item.apart owned).flip (byte.apart region).flip
  · exact savedPayload writes original pos bound shadow payload
      (vector.2.apart alive).flip (alloc.apart (alive.mono (fun _ h => .inl h))).flip
  · intro a k safe
    exact (writes a k (stackPrefix safe.2.2.1 (by decide))).trans
      ((keep a k safe.1 safe.2.2.1).trans (reads a k safe))

end BtcLean.Impl.ISA.X86.Verify
