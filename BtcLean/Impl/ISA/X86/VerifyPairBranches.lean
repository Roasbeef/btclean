import BtcLean.Impl.ISA.X86.VerifyPairOutcome
import BtcLean.Impl.ISA.X86.VerifyPushFinish

/-!
  # Return from either two-push verdict on x86-64

  The false arm goes directly to EVAL_FALSE. Only a true top item
  reaches the template calls and the witness check. Both arms must
  release two payloads and their enclosing array before returning.

  Checked claims:
  * False data reports status 2 even with an unexpected witness.
  * True data reports status 0 or 42 according to the witness check.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp fs canary ret array ptr address buf cap err code : Word} {ok : Bool}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {n k : Nat}

variable {enabled empty p2sh : Bool} {witness : Word}

/-- False data reports EVAL_FALSE without visiting the template
checks. The linked cleanup releases both payloads and the array. -/
theorem finishFalsePair
    (choice : TopChoice base sp fs (r 9) array (array + 48) m false s)
    (cleanup : Cleanup p live base sp fs canary ret r m)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (owned : PairOwned p live array ptr address n k)
    (items : PairHeaders m sp array ptr address n k) (away : Outside sp (r 9) array 48)
    (copy : Backup m sp)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 750 →
      PairReleases p live response base sp array ptr address n k start) :
    ThroughPair p live response base sp array ptr address n k s
      (Decided r live m sp fs ret 2 false) := by
  obtain ⟨pc, regs, flags, mem, tls⟩ := s
  obtain ⟨loc, same, thread, args, stop, start, _⟩ := choice
  dsimp only at loc same thread args stop start
  subst pc mem tls
  obtain ⟨_, u, path, entry, tls, leave, route⟩ :=
    routeFalse (f := flags) (fs := fs) cleanup.code.1 cleanup.access cleanup.write slot copy
      args start stop cleanup.code.2.1
  exact returnPairDecision cleanup slot keep owned items away path entry tls leave route
    (runtime u path entry)

/-- A true top item on the two-item stack accepts a script missing
both templates unless the enabled witness check sees a nonempty
witness. Both outcomes run the same three releases through RET. -/
theorem finishTruePair (tests : TemplateReady p m base sp fs (r 6))
    (inputs : TemplateInputs p m sp (r 6) witness array (array + 48) p2sh enabled empty)
    (validFlags : enabled = true → p2sh = true)
    (choice : TopChoice base sp fs (r 9) array (array + 48) m true s)
    (cleanup : Cleanup p live base sp fs canary ret r m)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (owned : PairOwned p live array ptr address n k)
    (items : PairHeaders m sp array ptr address n k) (away : Outside sp (r 9) array 48)
    (copy : Backup m sp)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 750 →
      PairReleases p live response base sp array ptr address n k start) :
    ThroughPair p live response base sp array ptr address n k s
      (Decided r live m sp fs ret (finalCode (!enabled || empty)) (!enabled || empty)) := by
  obtain ⟨pc, regs, f, mem, tls⟩ := s
  obtain ⟨loc, same, thread, args, _, _, yes⟩ := choice
  dsimp only at loc same thread args yes
  subst pc mem tls
  obtain ⟨_, mid, checks, heap, frame, chosen⟩ :=
    chooseMiss (f := f) tests inputs ⟨args, yes⟩ validFlags
  have text := (tests.text.after (cleared_frame m sp enabled)).after frame.whole
  obtain ⟨_, start, final, entry, tls, leave, ready⟩ :=
    publish text.1 tests.read tests.write slot (copy.after frame) chosen text.2.1
  have path := checks.trans final
  refine returnPairDecision cleanup slot keep owned items away path entry tls leave ?_
    (runtime start path entry)
  rw [ready]
  exact frame.routed _ _

end BtcLean.Impl.ISA.X86.Verify
