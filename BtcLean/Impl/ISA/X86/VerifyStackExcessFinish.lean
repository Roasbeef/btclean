import BtcLean.Impl.ISA.X86.VerifyOverNumber
import BtcLean.Impl.ISA.X86.VerifyStackOutcome
import BtcLean.Impl.ISA.X86.EvalPayloadExcess

/-!
  # Releasing the x86-64 main stack after a depth error

  EvalScript has inserted the first excess item and released its
  reader. VerifyScript skips the top test and witness routing. It
  retains the existing error and destroys all occupied payloads
  before freeing the entire array.

  Checked claims:
  * The interpreter's failed return preserves the verifier's caller frame.
  * The verifier returns false and retains the stack-size status after cleanup.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {items rest : Items} {bytes : List UInt8} {f : Flags}
  {remaining : Word → Prop} {low code err witness : Word}

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Payload

variable {bias data stop move : Word} {tokens : List Script.Token}
  {op : UInt8} {tail : List UInt8} {flags : Script.Flags} {wit : List (List UInt8)} {u : State}


/-- The status and private interpreter fields are the only changes
relevant to the verifier outside the main stack and execution data. -/
theorem excessFields
    (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : Excess.Failed p live s.regs sp low fs (r 9) (base + 523)
      array capacity items stop s.mem t)
    (status : Status p sp (r 9)) (depth : sp = low + 136) (frame : Span live sp 2640) :
    Fixed s.mem t.mem sp ∧
    ∀ a k, Protected live low sp (r 9) a k → readLE t.mem a k = readLE s.mem a k := by
  have same (a : Word) (k : Nat) (away : r 9 ≠ 0 → DisjointRead (r 9) 4 a k) :
      readLE t.mem a k = readLE (Eval.reportSuccess t.mem (r 9)) a k := by
    unfold Eval.reportSuccess
    split
    · rfl
    rename_i nz
    exact ((away nz).read_store _ _).symm
  constructor
  · intro off j lo hi obj outside
    rw [same _ _ (fun nz => by simpa using (status nz).2.field off.toNat j hi)]
    exact lockingFixed call done.effects status depth frame off j lo hi obj outside
  intro a j safe
  exact (same a j safe.2.2.2).trans (lockingRead call done.effects safe)

/-- The failed locking interpreter's stack passes to the linked
destructor with the original error. The verifier releases the occupied
prefix and the whole array and returns false with the caller restored. -/
theorem Suffix.finishExcess
    (h : Suffix p live remaining s.mem bias sp low fs r flags wit)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p s.mem sp (r 9) ret) (depth : sp = low + 136)
    (away : r 9 ≠ 0 → DisjointRead (low + 16) 120 (r 9) 4)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (done : Excess.Failed p live t.regs sp low fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
      array capacity items stop t.mem u)
    (runtime : ∀ k, CheckedTrace p u k → k.pc = bias + coreAMD64VerifyScriptBase + 750 →
      StackReleases p remaining response (bias + coreAMD64VerifyScriptBase)
        sp array capacity items k) :
    ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array capacity items u
      (Returned r remaining s.mem sp low fs ret false 7) := by
  have header := done.head
  rw [start.1.2.2.2.2.2.1] at header
  have main : MainStack p live u.mem sp array capacity items :=
    ⟨fun empty => by have := done.depth; simp [empty] at this,
      done.fits, header, done.stored⟩
  obtain ⟨same, keep⟩ := excessFields start.1 done ctx.status depth h.frame
  have old := h.cleanup ctx stack link path start
  have env := old.afterCount h.subset h.frame h.key.2 depth same keep done.mapped
  have backup : Backup t.mem sp := start.2.2.2.2.1.2.2.2.2
  obtain ⟨tail, ex, reserve⟩ := h.failureImage
  have code := done.mapped (Eval.preserve path tail ex) ex reserve
  have again : report u.mem (r 9) 7 = u.mem := done.reported away
  obtain ⟨_, k, run, addr, thread, leave, route⟩ :=
    routeFailure start.1 done.pc done.tls done.restored done.no done.head again
      env.code.1 env.code.2.1 code ex env.access env.write (same.backup backup)
  obtain ⟨enter, back, clean, dest, deleted, before, out, trace, stop, step, pc, tls,
      restored, value, result, final⟩ :=
    returnStackDecision env ctx.status h.status h.frame h.subset main run addr thread leave
      route (runtime k run addr)
  refine ⟨enter, back, clean, dest, deleted, before, out, trace, stop, step,
    pc, tls, restored, value, result, ?_⟩
  intro a k safe
  have prior := keep a k ⟨safe.1.mono h.subset, safe.2⟩
  exact (final a k safe.1 safe.2.2).trans (prior.trans (start.2.1 a k safe.2.2))

end BtcLean.Impl.ISA.X86.Verify
