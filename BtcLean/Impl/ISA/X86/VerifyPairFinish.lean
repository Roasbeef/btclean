import BtcLean.Impl.ISA.X86.VerifyPairBranches
import BtcLean.Impl.ISA.X86.VerifyPairMapped

/-!
  # x86-64 verification after a two-item interpreter return

  The second payload supplies the truth value. The original script
  and witness object survive the interpreter's stack changes and
  remain available to the verifier's template and witness checks.

  Checked claims:
  * The original locking bytes still supply both template misses.
  * The top scan determines the final status and the caller's Boolean.
  * The caller retains protected reads through the three releases.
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
  {token : Script.Token} {tail : List UInt8}
  {ptr move a base dest array address : Word} {bytes payload rest : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

/-- After both pushes, the original first push still determines
the result of the two linked template checks. -/
theorem Suffix.pairChecks
    (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (bytes : UserSpan p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (limit : (op :: tail).length ≤ 10000)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (run : PairPushed p live response bias move sp low fs (r 9)
      ptr dest array address token.data payload t u)
    (write : UserSpan p.writable (low + 16) 120) :
    TemplateReady p u.mem (bias + coreAMD64VerifyScriptBase) sp fs (r 6) := by
  obtain ⟨_, _, _, _, _, _, _, effects⟩ := run.2.2
  exact h.pushChecksFrom ctx locking span gap bytes parse pos limit path start effects
    (fun image exec held => run.mapped write image exec held)

/-- The actual top scan selects the verdict and status. From
either branch the linked cleanup frees both payloads and their
48-byte array, preserving the verifier caller's protected reads. -/
theorem Suffix.finishPair
    (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p s.mem sp (r 9) ret)
    (bound : payload.length ≤ 520) (depth : sp = low + 136)
    (write : UserSpan p.writable (low + 16) 120)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (run : PairPushed p live response bias move sp low fs (r 9)
      ptr dest array address bytes payload t u)
    (tests : TemplateReady p u.mem (bias + coreAMD64VerifyScriptBase) sp fs (r 6))
    (release : ∀ k, CheckedTrace p u k → k.pc = bias + coreAMD64VerifyScriptBase + 750 →
      PairReleases p remaining response (bias + coreAMD64VerifyScriptBase) sp array ptr address
        bytes.length payload.length k) :
    let truth := Script.castToBool payload
    let ok := truth && (!flags.witness || items.isEmpty)
    ∃ v, CheckedTrace p u v ∧
      ThroughPair p remaining response (bias + coreAMD64VerifyScriptBase) sp array ptr address
        bytes.length payload.length v
        (Returned r remaining s.mem sp low fs ret ok (pushStatus truth ok)) := by
  obtain ⟨mapped, ex, _⟩ := truthPrefix tests.text h.image
  obtain ⟨_, v, trace, choice⟩ := run.test start.1 bound ctx.read ctx.write mapped ex
  obtain ⟨_, owned, _, _, _, _, header, first, second, kept⟩ := id run
  have same := lockingFixed start.1 kept ctx.status depth h.frame
  have inputs := (h.inputs start).afterMain start.1 kept (fun yes => (h.vector yes).1) same header
  have cleanup := Cleanup.locking start.1 kept (h.cleanup ctx stack link path start)
    h.subset h.frame h.key.2 depth same (fun code ex span => run.mapped write code ex span)
  have allocated := owned.2.2.2.1
  have away : Outside sp (r 9) array 48 :=
    ⟨by simpa using (allocated.apart ((h.frame.field 0 2632 (by decide)).mono
      (fun _ x => .inl x))).flip,
      fun nz => (allocated.apart ((h.status nz).mono (fun _ x => .inl (h.subset _ x)))).flip⟩
  rw [start.1.2.2.2.2.2.1] at header
  have pair := pairHeaders (sp := sp) header first.1 second.1
  have space := owned.restrict h.subset
  have copy : Backup t.mem sp := start.2.2.2.2.1.2.2.2.2
  have decided :
      let truth := Script.castToBool payload
      let ok := truth && (!flags.witness || items.isEmpty)
      ThroughPair p remaining response (bias + coreAMD64VerifyScriptBase) sp array ptr address
        bytes.length payload.length v
        (Decided r remaining u.mem sp fs ret (pushStatus truth ok) ok) := by
    cases value : Script.castToBool payload <;> rw [value] at choice
    · exact finishFalsePair choice cleanup ctx.status h.status space pair away (same.backup copy)
        (fun k reach addr => release k (trace.trans reach) addr)
    exact finishTruePair tests inputs h.valid choice cleanup ctx.status h.status space pair away
      (same.backup copy) (fun k reach addr => release k (trace.trans reach) addr)
  obtain ⟨enter, clean, dest, mid, back, payloads, free, before, out, tail, stop, step, pc,
      thread, restored, value, status, final⟩ := decided
  refine ⟨v, trace, enter, clean, dest, mid, back, payloads, free, before, out, tail, stop,
    step, pc, thread, restored, value, status, ?_⟩
  intro a k safe
  have prior := lockingRead start.1 kept (a := a) (j := k) ⟨safe.1.mono h.subset, safe.2⟩
  exact (final a k safe.1 safe.2.2).trans (prior.trans (start.2.1 a k safe.2.2))

end BtcLean.Impl.ISA.X86.Verify
