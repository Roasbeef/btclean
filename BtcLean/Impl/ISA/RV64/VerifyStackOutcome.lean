import BtcLean.Impl.ISA.RV64.VerifyStackDecision
import BtcLean.Impl.ISA.RV64.VerifyPairOutcome

/-!
  # Returning after the last RV64 payload is tested

  A false top takes the direct failure branch. A true top on
  this path reaches the nonmatching template checks. The status
  and verdict survive all releases on either path.

  Checked claims:
  * A false top reports status two.
  * Otherwise a nonempty unexpected witness determines rejection.
  * Both branches use the complete stack destructor.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {outer : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

variable {witness : Word} {enabled empty p2sh ok : Bool} {u v : State}

/-- A false top item selects status two. The verifier frees all
payloads and the array and returns zero with the guard checked. -/
theorem returnFalseStack (env : Cleanup p live base sp guard canary r m)
    (choice : TopChoice base sp guard r regs m false s)
    (copy : EmptyCopy m sp) (view : MainStack p live m sp array capacity items)
    (slot : StatusSlot p live sp guard array (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      StackReleases p live response base sp array capacity items start) :
    ThroughStack p live response base sp array capacity items s (fun out =>
      out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = 0 ∧
      (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 2) ∧
      Tokenizer.Keeps live (report m (r 15) 2) out.mem) := by
  obtain ⟨loc, rs, heap⟩ := s
  obtain ⟨pc, same, args, _⟩ := choice
  dsimp only at pc same args
  subst loc heap
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨start, path, dest, ready, written⟩ :=
    rejectItem env.code.1 env.frame.1 aligned args copy (fun nz => (slot nz).1) env.code.2.1
  exact returnReportedStack env view slot path dest ready written (runtime start path dest)

/-- After the witness test, the linked code reports the selected
status and returns the corresponding verdict through cleanup. -/
theorem returnStackDecision (env : Cleanup p live base sp guard canary r m)
    (mapped : Text.Mapped base verdictCode m) (ex : TextAccess p base verdictCode.size)
    (decision : Decision base sp guard r m ok s)
    (copy : EmptyCopy m sp) (null : readLE m (sp + 104) 8 = 0)
    (view : MainStack p live m sp array capacity items)
    (slot : StatusSlot p live sp guard array (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      StackReleases p live response base sp array capacity items start) :
    ThroughStack p live response base sp array capacity items s (Decided r live m ok) := by
  obtain ⟨pc, same, args⟩ := decision
  subst m
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨start, path, dest, written, ready⟩ := publish mapped env.frame.1 aligned pc args
    copy null (fun nz => (slot nz).1) (fun nz => (slot nz).2.2.1) ex
  exact returnReportedStack env view slot path dest ready written (runtime start path dest)

/-- On a true top item, an unexpected witness is the only remaining
reason for rejection on the nonmatching template path. -/
theorem finishStackShort (env : TemplateEnv p s.mem base sp low guard witness r enabled empty)
    (safe : ClearSafe base sp witness r enabled)
    (truth : TopChoice base sp guard r regs m true s) (source : regs 18 = witness)
    (flag : r 13 &&& 2048 = if enabled then 2048 else 0)
    (bit : readLE s.mem (sp + 8) 8 = if p2sh then 1 else 0)
    (flags : enabled → p2sh) (off : r 13 &&& 256 = 0)
    (cleanup : Cleanup p live base sp guard canary r s.mem)
    (key : DisjointRead sp 128 guard 8)
    (view : MainStack p outer s.mem sp array capacity items) (copy : EmptyCopy s.mem sp)
    (frame : Span outer sp 128) (scratch : Span outer low 120)
    (sub : ∀ x, live x → outer x)
    (slot : StatusSlot p live sp guard array (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      StackReleases p live response base sp array capacity items start) :
    ThroughStack p live response base sp array capacity items s (fun out =>
      ∃ heap, Routed sp low m heap ∧ Decided r live heap (!(enabled && !empty)) out) := by
  have eq := truth.2.1
  subst m
  obtain ⟨t, path, change, decision⟩ := routeShort env safe truth source flag bit flags off
  have next := cleanup.routed path change key env.key.2
  have updated := (view.routed change frame scratch).restrict sub
  have text := env.code.executed path
  obtain ⟨start, back, run, dest, releases, before, out, tail, ret, step, result⟩ :=
    returnStackDecision next text.1 text.2.1 decision (copy.routed change) change.2.2.2 updated slot
      (fun entry prefixRun => runtime entry (path.trans prefixRun))
  exact ⟨start, back, path.trans run, dest, releases, before, out, tail, ret, step,
    t.mem, change, result⟩

end BtcLean.Impl.ISA.RV64.Verify
