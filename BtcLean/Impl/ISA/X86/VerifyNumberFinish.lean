import BtcLean.Impl.ISA.X86.VerifyPositiveSpend

/-!
  # Releasing a positive singleton after template checks

  The positive stack item survives until the verifier decides the
  result. Its exact allocations supply both sized delete arguments.

  Checked claims:
  * The stack item selects the true branch.
  * Checked template misses give success or unexpected witness and
    the released stack leaves the original caller and status intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Success Both Effects)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}

/-- With both template misses proved in the reached memory, the
verifier checks the witness and returns the corresponding Boolean
after releasing the payload and vector. -/
theorem Suffix.finishNumber
    (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p s.mem sp (r 9) ret)
    (pos : 0 < n) (bound : n ≤ 16) (depth : sp = low + 136)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (run : Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf fresh t u)
    (done : Success p live t.regs t.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
      n buf fresh u)
    (tests : TemplateReady p u.mem (bias + coreAMD64VerifyScriptBase) sp fs (r 6))
    (release : ReleasePair p live remaining response (bias + coreAMD64VerifyScriptBase)
      (bias + coreAMD64EvalScriptBase) sp low t) :
    let ok := !flags.witness || items.isEmpty
    ∃ v, CheckedTrace p u v ∧
      ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh buf 1 v
        (Returned r remaining s.mem sp low fs ret ok (finalCode ok)) := by
  obtain ⟨mapped, ex, _⟩ := truthPrefix tests.text h.image
  obtain ⟨_, v, trace, choice⟩ := testPositive start.1 done pos bound ctx.read ctx.write mapped ex
  have item := positiveElement start.1 done
  obtain ⟨_, _, _, _, byte, alloc, header, _, kept⟩ := done
  have same := lockingFixed start.1 kept ctx.status depth h.frame
  have inputs := (h.inputs start).afterEval start.1 kept (fun yes => (h.vector yes).1) same header
  have cleanup := Cleanup.locking start.1 kept (h.cleanup ctx stack link path start)
    h.subset h.frame h.key.2 depth same (fun code ex span => run.mapped code ex span)
  have away := positiveApart (err := r 9) alloc h.frame (fun nz => (h.status nz).mono h.subset)
  have copy : Backup t.mem sp := start.2.2.2.2.1.2.2.2.2
  obtain ⟨enter, mid, back, clean, dest, payload, free, before, out, tail, stop, step, pc,
      thread, restored, value, status, final⟩ :=
    finishMiss (response := response) tests.text tests.read tests.write
      (fun args => chooseMiss tests inputs args h.valid) choice cleanup ctx.status h.status
      item away.1 (same.backup copy)
      (fun k reach addr => release buf fresh k (run.append (trace.trans reach)) byte alloc addr)
  refine ⟨v, trace, enter, mid, back, clean, dest, payload, free, before, out, tail, stop,
    step, pc, thread, restored, value, status, ?_⟩
  intro a k safe
  have prior := lockingRead start.1 kept (a := a) (j := k) ⟨safe.1.mono h.subset, safe.2⟩
  exact (final a k safe.1 safe.2.2).trans (prior.trans (start.2.1 a k safe.2.2))

end BtcLean.Impl.ISA.X86.Verify
