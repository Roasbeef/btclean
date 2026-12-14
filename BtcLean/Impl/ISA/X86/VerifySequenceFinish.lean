import BtcLean.Impl.ISA.X86.VerifyStackBranches
import BtcLean.Impl.ISA.X86.VerifySequenceTop

/-!
  # From the locking interpreter return to the x86-64 caller

  The first token excludes both templates and the last payload
  determines truth. The intermediate stack elements are retained
  until the destructor reaches their individual release requests.

  Checked claims:
  * The linked template checks use the original locking bytes.
  * The final status distinguishes false data from an unexpected witness.
  * All occupied payloads and the whole array are released before RET.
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

/-- From the actual locking interpreter call and its successful
return, the linked verifier tests the final payload, checks the
templates when required and returns after all stack releases. -/
theorem Suffix.finishSequence
    (h : Suffix p live remaining s.mem bias sp low fs r flags wit)
    (seq : Spend.PushSequence (op :: tail) tokens) (limit : (op :: tail).length ≤ 10000)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p s.mem sp (r 9) ret) (depth : sp = low + 136)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (read : UserSpan p.readable data (op :: tail).length)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (values : items.map Prod.snd = tokens.map Script.Token.data)
    (done : Sequence.Success p live t.regs sp low fs (r 9)
      (bias + coreAMD64VerifyScriptBase + 523) array capacity items t.mem u)
    (release : ∀ k, CheckedTrace p u k → k.pc = bias + coreAMD64VerifyScriptBase + 750 →
      StackReleases p remaining response (bias + coreAMD64VerifyScriptBase)
        sp array capacity items k) :
    let truth := Spend.pushTruth tokens
    let ok := truth && (!flags.witness || wit.isEmpty)
    ∃ v, CheckedTrace p u v ∧
      ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array capacity items v
        (Returned r remaining s.mem sp low fs ret ok (pushStatus truth ok)) := by
  have main := sequenceStack seq values start.1 done
  obtain ⟨_, _, _, _, header, _, _, effects, images⟩ := id done
  obtain ⟨token, _, _, _, parse, pos, _⟩ := seq.read
  have tests := h.pushChecksFrom ctx locking span gap read parse pos limit path start effects images
  obtain ⟨mapped, ex, _⟩ := truthPrefix tests.text h.image
  obtain ⟨_, v, trace, choice⟩ := testSequence main seq values start.1 done ctx.read ctx.write
    mapped ex
  have same := lockingFixed start.1 effects ctx.status depth h.frame
  have inputs := (h.inputs start).afterMain start.1 effects (fun yes => (h.vector yes).1)
    same header
  have cleanup := Cleanup.locking start.1 effects (h.cleanup ctx stack link path start)
    h.subset h.frame h.key.2 depth same images
  have copy : Backup t.mem sp := start.2.2.2.2.1.2.2.2.2
  obtain ⟨enter, back, clean, dest, deleted, before, out, tail, stop, step, pc,
      thread, restored, value, status, final⟩ :=
    finishStackChoice tests inputs h.valid choice cleanup ctx.status h.status h.frame h.subset
      main (same.backup copy) (fun k reach addr => release k (trace.trans reach) addr)
  refine ⟨v, trace, enter, back, clean, dest, deleted, before, out, tail, stop, step, pc,
    thread, restored, value, status, ?_⟩
  intro a k safe
  have original := lockingRead start.1 effects (a := a) (j := k) ⟨safe.1.mono h.subset, safe.2⟩
  exact (final a k safe.1 safe.2.2).trans (original.trans (start.2.1 a k safe.2.2))

end BtcLean.Impl.ISA.X86.Verify
