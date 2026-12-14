import BtcLean.Impl.ISA.X86.VerifyStackOutcome
import BtcLean.Impl.ISA.X86.VerifyPushFinish

/-!
  # The x86-64 top item and witness branches

  The false branch skips both template checks. A true top enters
  the applicable checks for scripts missing the two templates.
  Both paths then destroy the same owned stack.

  Checked claims:
  * False data reports EVAL_FALSE before the witness check.
  * True data returns success or reports an unexpected witness.
  * The checked return follows destruction of the occupied stack and array.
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

/-- After the truth scan, false data reports status 2. A true top
reports status 42 for an unexpected witness and 0 otherwise. Each
path frees the owned stack and restores the caller's registers. -/
theorem finishStackChoice {enabled empty p2sh truth : Bool}
    (tests : TemplateReady p m base sp fs (r 6))
    (inputs : TemplateInputs p m sp (r 6) witness array (stackEnd array items)
      p2sh enabled empty)
    (validFlags : enabled = true → p2sh = true)
    (choice : TopChoice base sp fs (r 9) array (stackEnd array items) m truth s)
    (cleanup : Cleanup p remaining base sp fs canary ret r m)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span remaining (r 9) 4)
    (frame : Span live sp 2640) (sub : ∀ a, remaining a → live a)
    (stack : MainStack p live m sp array capacity items) (copy : Backup m sp)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 750 →
      StackReleases p remaining response base sp array capacity items start) :
    let ok := truth && (!enabled || empty)
    ThroughStack p remaining response base sp array capacity items s
      (Decided r remaining m sp fs ret (pushStatus truth ok) ok) := by
  obtain ⟨pc, regs, flags, mem, tls⟩ := s
  obtain ⟨loc, same, thread, args, stop, beginPtr, yes⟩ := choice
  dsimp only at loc same thread args stop beginPtr yes
  subst pc mem tls
  cases truth
  · obtain ⟨_, u, path, entry, tls, leave, route⟩ :=
      routeFalse (f := flags) (fs := fs) cleanup.code.1 cleanup.access cleanup.write slot copy
        args beginPtr stop cleanup.code.2.1
    exact returnStackDecision cleanup slot keep frame sub stack path entry tls leave route
      (runtime u path entry)
  obtain ⟨_, mid, checks, heap, temp, chosen⟩ :=
    chooseMiss (f := flags) tests inputs ⟨args, yes⟩ validFlags
  have text := (tests.text.after (cleared_frame m sp enabled)).after temp.whole
  obtain ⟨_, start, final, entry, tls, leave, ready⟩ :=
    publish text.1 tests.read tests.write slot (copy.after temp) chosen text.2.1
  have path := checks.trans final
  refine returnStackDecision cleanup slot keep frame sub stack path entry tls leave ?_
    (runtime start path entry)
  rw [ready]
  exact temp.routed _ _

end BtcLean.Impl.ISA.X86.Verify
