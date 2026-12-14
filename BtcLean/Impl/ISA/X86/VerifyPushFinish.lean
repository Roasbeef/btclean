import BtcLean.Impl.ISA.X86.VerifyPushTemplates

/-!
  # Both Boolean outcomes of a pushed stack item

  A false item reports EVAL_FALSE before template checks. A true
  item may still encounter an unexpected witness. Either branch
  destroys the same two allocations.

  Checked claims:
  * The verifier returns the selected Boolean and optional status.
  * The release arguments contain the actual data length and the
  *   original 24-byte header.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

/-- False data takes precedence over any unexpected witness. -/
def pushStatus (truth ok : Bool) : Word := if truth then finalCode ok else 2

/-- The false branch reports EVAL_FALSE and frees both allocations
without invoking either script template predicate. -/
theorem finishFalsePush
    (choice : TopChoice base sp fs (r 9) fresh (fresh + 24) m false s)
    (cleanup : Cleanup p remaining base sp fs canary ret r m)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span remaining (r 9) 4)
    (item : OneItem p m sp fresh ptr (word n)) (away : Outside sp (r 9) fresh 24)
    (copy : Backup m sp)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 750 →
      Releases p remaining response base sp fresh ptr (word n) start) :
    ThroughCleanup p remaining response base sp fresh ptr (word n) s
      (Decided r remaining m sp fs ret 2 false) := by
  obtain ⟨pc, regs, flags, mem, tls⟩ := s
  obtain ⟨loc, same, thread, args, stop, start, _⟩ := choice
  dsimp only at loc same thread args stop start
  subst pc mem tls
  obtain ⟨_, u, path, entry, tls, leave, route⟩ :=
    routeFalse (f := flags) (fs := fs) cleanup.code.1 cleanup.access cleanup.write slot copy
      args start stop cleanup.code.2.1
  exact returnDecision cleanup slot keep item away path entry tls leave route
    (runtime u path entry)

/-- The returned data select the false or true path. Each path
carries the linked stack destructor through its final RET. -/
theorem Suffix.finishPush
    (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p s.mem sp (r 9) ret)
    (bound : bytes.length ≤ 520) (depth : sp = low + 136)
    (write : UserSpan p.writable (low + 16) 120)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (run : Pushed p live response bias move sp low fs (r 9) buf fresh ptr bytes t u)
    (tests : TemplateReady p u.mem (bias + coreAMD64VerifyScriptBase) sp fs (r 6))
    (release : ∀ k, CheckedTrace p u k → k.pc = bias + coreAMD64VerifyScriptBase + 750 →
      Releases p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh ptr
        (word bytes.length) k) :
    let truth := Script.castToBool bytes
    let ok := truth && (!flags.witness || items.isEmpty)
    ∃ v, CheckedTrace p u v ∧
      ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh ptr
        (word bytes.length) v
        (Returned r remaining s.mem sp low fs ret ok (pushStatus truth ok)) := by
  obtain ⟨mapped, ex, _⟩ := truthPrefix tests.text h.image
  obtain ⟨_, v, trace, choice⟩ := run.test start.1 bound ctx.read ctx.write mapped ex
  have item := run.item start.1
  obtain ⟨_, alloc, _, _, _, _, _, header, _, kept⟩ := id run
  have same := lockingFixed start.1 kept ctx.status depth h.frame
  have inputs := (h.inputs start).afterEval start.1 kept (fun yes => (h.vector yes).1) same header
  have cleanup := Cleanup.locking start.1 kept (h.cleanup ctx stack link path start)
    h.subset h.frame h.key.2 depth same (fun code ex span => run.mapped write code ex span)
  have away : Outside sp (r 9) fresh 24 :=
    ⟨by simpa using (alloc.apart (h.frame.field 0 2632 (by decide))).flip,
      fun nz => (alloc.apart ((h.status nz).mono h.subset)).flip⟩
  have copy : Backup t.mem sp := start.2.2.2.2.1.2.2.2.2
  have decided :
      let truth := Script.castToBool bytes
      let ok := truth && (!flags.witness || items.isEmpty)
      ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh ptr
        (word bytes.length) v (Decided r remaining u.mem sp fs ret (pushStatus truth ok) ok) := by
    cases value : Script.castToBool bytes <;> rw [value] at choice
    · exact finishFalsePush choice cleanup ctx.status h.status item away (same.backup copy)
        (fun k reach addr => release k (trace.trans reach) addr)
    exact finishMiss tests.text tests.read tests.write (fun args => chooseMiss tests inputs args
      h.valid) choice cleanup ctx.status h.status item away (same.backup copy)
        (fun k reach addr => release k (trace.trans reach) addr)
  obtain ⟨enter, mid, back, clean, dest, payload, free, before, out, tail, stop, step, pc,
      thread, restored, value, status, final⟩ := decided
  refine ⟨v, trace, enter, mid, back, clean, dest, payload, free, before, out, tail, stop,
    step, pc, thread, restored, value, status, ?_⟩
  intro a k safe
  have prior := lockingRead start.1 kept (a := a) (j := k) ⟨safe.1.mono h.subset, safe.2⟩
  exact (final a k safe.1 safe.2.2).trans (prior.trans (start.2.1 a k safe.2.2))

end BtcLean.Impl.ISA.X86.Verify
