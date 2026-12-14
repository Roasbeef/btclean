import BtcLean.Impl.ISA.X86.VerifyDupEntry

/-!
  # Services on the x86-64 OP_DUP path

  The first invocation has already released its reader. The next
  invocation uses a new temporary before growing the original stack.
  The verifier destroys both resulting items after the truth test.

  Checked claims:
  * Given replies at the reached calls, the locking interpreter and
    verifier return the truth of the original unlocking payload.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop ret array address : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

/-- The runtime supplies the duplication handler for every locking
call reached by the unlocking path and the verifier's final releases
after that interpreter returns. -/
def DupRuntime (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (bias move sp low fs canary : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (bytes : List UInt8) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∀ fresh ptr s,
    SplitPath p live response bias move sp low fs canary r f m fresh ptr bytes s →
    Eval.Dup.Runtime p live response bias move sp low fs (s.regs 7) fresh ptr bytes s ∧
    ∀ array address t k,
      DupPushed p live response bias move sp low fs (r 9) fresh ptr array address bytes s t →
      CheckedTrace p t k → k.pc = base + 750 →
      StackReleases p remaining response base sp array 2
        [(ptr, bytes), (address, bytes)] k

/-- The linked locking interpreter returns two copies, and the
verifier scans the last, releases both and returns the verdict. -/
theorem DupRuntime.returned
    (runtime : DupRuntime p live remaining response bias move sp low fs canary r f m bytes)
    (path : SplitPath p live response bias move sp low fs canary r f m fresh ptr bytes s)
    (start : SplitReady p live bias sp low fs canary ret data stop r m fresh ptr bytes [0x76] s)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (table : DupTable p live m bias sp low (r 9))
    (stack : r 4 = sp + 2632) (off : r 1 = 0)
    (h : Zero p live remaining m bias sp low fs canary r)
    (scratch : Span live low 136)
    (text : TemplateText p m sp (bias + coreAMD64VerifyScriptBase) verdictCode)
    (image : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size) :
    let truth := Script.castToBool bytes
    ∃ array address t u,
      DupPushed p live response bias move sp low fs (r 9) fresh ptr array address bytes s t ∧
      CheckedTrace p t u ∧
      ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, bytes), (address, bytes)] u
        (Returned r remaining m sp low fs ret truth (pushStatus truth truth)) := by
  obtain ⟨insert, release⟩ := runtime fresh ptr s path
  obtain ⟨array, address, t, done⟩ :=
    start.duplicate h.frame scratch nonempty bound table insert
  have call := start.passed.call
  obtain ⟨u, trace, ret⟩ :=
    start.finishPair path done.2 (LockPair.main done.2 call)
      (fun mapped ex => LockPair.test done.2 call start.ctx.read start.ctx.write mapped bound ex)
      stack off h text image (release array address t · done)
  exact ⟨array, address, t, u, done, trace, ret⟩

end BtcLean.Impl.ISA.X86.Verify
