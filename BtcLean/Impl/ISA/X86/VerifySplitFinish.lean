import BtcLean.Impl.ISA.X86.VerifySplitResult
import BtcLean.Impl.ISA.X86.VerifySplitDecision

/-!
  # The checked return after one push on each side

  The locking interpreter acquired a new array. The verifier
  scans its second element and releases both payloads followed
  by that array, under the same runtime as the earlier calls.

  Checked claims:
  * The second interpreter retains the link, saved registers and
    guard from the very first verifier entry.
  * The locking payload determines success or EVAL_FALSE at RET.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

variable {payload program : List UInt8} {ret array address : Word}

private theorem cleanupAtLock
    (path : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload s)
    (start : SplitReady p live bias sp low fs canary ret data stop r m fresh ptr payload program s)
    (stack : r 4 = sp + 2632) (h : Zero p live remaining m bias sp low fs canary r) :
    Cleanup p remaining (bias + coreAMD64VerifyScriptBase) sp fs canary ret r s.mem := by
  have release := h.release
  rw [← releaseLocation bias] at release
  have ctx := start.ctx
  have align : (sp + 1864#64).toNat % 16 = 8 := by
    have := ctx.aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have code : Span remaining (bias + coreAMD64VerifyScriptBase) part.size := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      h.text.2.2.field 0 part.size (by decide +kernel)
  exact ⟨⟨ctx.text, ctx.exec, code⟩,
    ⟨path.mapped h.copy.write release.1 release.2.1 (release.2.2.mono h.subset), release.2⟩,
    ctx.read, ctx.write, h.active, align, stack, start.link, start.passed.saved,
    ctx.tls, ctx.away, h.key, ctx.value⟩

/-- A locking interpreter return with the two payloads leads to
the true or false result of the last item and a checked caller RET.
Neither template predicate needs to be loaded with flags clear. -/
theorem SplitReady.finishPair
    (start : SplitReady p live bias sp low fs canary ret data stop r m fresh ptr payload program s)
    (path : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload s)
    (done : LockPair p live bias sp low fs (r 9) ptr array address payload bytes s t)
    (main : MainStack p live t.mem sp array 2 [(ptr, payload), (address, bytes)])
    (test : Mapped (bias + coreAMD64VerifyScriptBase) truthCode t.mem →
      UserSpan p.executable (bias + coreAMD64VerifyScriptBase) truthCode.size →
      CheckedArrives p t (TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9) array
        (array + 48) t.mem (Script.castToBool bytes)))
    (stack : r 4 = sp + 2632) (off : r 1 = 0)
    (h : Zero p live remaining m bias sp low fs canary r)
    (text : TemplateText p m sp (bias + coreAMD64VerifyScriptBase) verdictCode)
    (image : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size)
    (release : ∀ k, CheckedTrace p t k → k.pc = bias + coreAMD64VerifyScriptBase + 750 →
      StackReleases p remaining response (bias + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, payload), (address, bytes)] k) :
    let truth := Script.castToBool bytes
    ∃ v, CheckedTrace p t v ∧
      ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, payload), (address, bytes)] v
        (Returned r remaining m sp low fs ret truth (pushStatus truth truth)) := by
  have call := start.passed.call
  have ctx := start.ctx
  obtain ⟨_, _, _, _, _, _, _, effects, images⟩ := done
  have now : TemplateText p t.mem sp (bias + coreAMD64VerifyScriptBase) verdictCode :=
    ⟨images (path.mapped h.copy.write text.1 text.2.1 image) text.2.1 image, text.2⟩
  obtain ⟨mapped, ex, _⟩ := truthPrefix now image
  obtain ⟨_, v, trace, choice⟩ := test mapped ex
  have same := lockingFixed call effects ctx.status h.copy.depth h.frame
  obtain ⟨inputs, copy⟩ := start.passed.disabled (empty := true) off same main
  have cleanup := Cleanup.locking call effects (cleanupAtLock path start stack h)
    h.subset h.frame h.copy.key.2.2.2.1 h.copy.depth same images
  obtain ⟨enter, back, clean, dest, deleted, before, out, tail, stop, step, pc,
      thread, restored, value, status, final⟩ :=
    finishPlainChoice now ctx.aligned inputs choice cleanup ctx.status h.status h.frame h.subset
      main copy (fun k reach addr => release k (trace.trans reach) addr)
  refine ⟨v, trace, enter, back, clean, dest, deleted, before, out, tail, stop, step, pc,
    thread, restored, value, status, ?_⟩
  intro a k safe
  have keep : Protected live low sp (r 9) a k := ⟨safe.1.mono h.subset, safe.2⟩
  have original := lockingRead call effects keep
  exact (final a k safe.1 safe.2.2).trans (original.trans (start.passed.reads a k keep))

/-- For a push in each script, the caller returns the second
item’s truth after both stack releases and the outer return. -/
theorem SplitReady.finish
    (start : SplitReady p live bias sp low fs canary ret data stop r m fresh ptr payload program s)
    (path : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload s)
    (done : SplitPushed p live response bias move sp low fs (r 9) fresh ptr array address
      payload bytes s t)
    (bound : bytes.length ≤ 520) (stack : r 4 = sp + 2632) (off : r 1 = 0)
    (h : Zero p live remaining m bias sp low fs canary r)
    (text : TemplateText p m sp (bias + coreAMD64VerifyScriptBase) verdictCode)
    (image : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size)
    (release : ∀ k, CheckedTrace p t k → k.pc = bias + coreAMD64VerifyScriptBase + 750 →
      StackReleases p remaining response (bias + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, payload), (address, bytes)] k) :
    let truth := Script.castToBool bytes
    ∃ v, CheckedTrace p t v ∧
      ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, payload), (address, bytes)] v
        (Returned r remaining m sp low fs ret truth (pushStatus truth truth)) :=
  start.finishPair path done.2 (done.main start.passed.call)
    (fun mapped ex => done.test start.passed.call start.ctx.read start.ctx.write mapped bound ex)
    stack off h text image release

end BtcLean.Impl.ISA.X86.Verify
