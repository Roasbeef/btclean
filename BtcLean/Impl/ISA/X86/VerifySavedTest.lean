import BtcLean.Impl.ISA.X86.VerifySavedEmpty

/-!
  # The x86-64 truth branch after saving the unlocking stack

  The locking interpreter does not push a new item. The linked
  verifier tests the original number pushed by scriptSig.

  Checked claims:
  * After the empty locking program the verifier reads the original
    stack item and takes the true branch at offset 950.
  * The test leaves the saved stack and caller frame intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias base sp low fs canary buf src dst ptr : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State} {s t u v w : State}

/-- The positive item on the main stack selects the linked true
branch while the separate saved stack stays in memory. -/
theorem testSavedNumber (text : TemplateText p w.mem sp base verdictCode)
    (body : Span live base verdictCode.size)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (pos : 0 < n) (bound : n ≤ 16) (alloc : SavedStorage p live buf src dst ptr)
    (back : SavedBack live base sp low fs canary r m buf src dst ptr n w) :
    CheckedArrives p w (TopChoice base sp fs (r 9) src (src + 24) w.mem true) := by
  obtain ⟨pc, regs, fl, mem, tls⟩ := w
  obtain ⟨addr, seg, top, bp, status, ok, _, _, _, _, ⟨header, _, item, _⟩, _⟩ := back
  dsimp only at addr seg top bp status ok header item text ⊢
  subst pc tls
  obtain ⟨mapped, ex, _⟩ := truthPrefix text body
  exact positiveItem mapped read write top bp status ok pos bound alloc.1 alloc.2.1 header item ex

/-- The locking script receives the main stack, returns success,
and the verifier reaches the true continuation for that original
item. The second program is empty in either prevector layout. -/
theorem runSavedEmpty
    (ctx : Context p m bias sp fs (r 9) canary)
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (text : TemplateText p m sp (bias + coreAMD64VerifyScriptBase) verdictCode)
    (body : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size)
    (guards : SavedGuards live bias low) (pos : 0 < n) (bound : n ≤ 16)
    (frame : Span live sp 2640) (slot : r 9 ≠ 0 → Span live (r 9) 4)
    (pk : EmptyScript p m sp (r 9) (r 6))
    (obj : Span live (r 6) 32 ∧ DisjointRead low 136 (r 6) 32)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (run : Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t)
    (copy : Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u)
    (setup : CheckedTrace p u v) (alloc : SavedStorage p live buf src dst ptr)
    (call : SavedCall live (bias + coreAMD64VerifyScriptBase) sp low fs canary
      r m buf src dst ptr n v) :
    ∃ w x, CheckedTrace p v w ∧
      SavedBack live (bias + coreAMD64VerifyScriptBase) sp low fs canary
        r m buf src dst ptr n w ∧
      CheckedTrace p w x ∧
      TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9) src (src + 24) w.mem true x := by
  have now := call.context ctx num body guards path run copy setup
  obtain ⟨_, w, locked, back⟩ :=
    evaluateSavedEmpty now (call.empty pk obj) pos bound frame slot alloc call
  have image : TemplateText p w.mem sp (bias + coreAMD64VerifyScriptBase) verdictCode :=
    ⟨savedImage path run copy (setup.trans locked) text.1 text.2.1 text.2.2 body, text.2⟩
  obtain ⟨_, x, branch, choice⟩ :=
    testSavedNumber image body ctx.read ctx.write pos bound alloc back
  exact ⟨w, x, locked, back, branch, choice⟩

end BtcLean.Impl.ISA.X86.Verify
