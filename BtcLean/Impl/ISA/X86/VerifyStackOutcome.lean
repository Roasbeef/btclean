import BtcLean.Impl.ISA.X86.VerifyStackView

/-!
  # Returning the x86-64 verdict after stack cleanup

  The chosen branch publishes status and reaches the first
  destructor comparison. The status slot lies outside the spills
  and remains protected across every reached delete request.

  Checked claims:
  * The selected Boolean and optional status reach the real caller.
  * Other live reads outside verifier writes remain unchanged.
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

/-- A checked path reaches the first destructor comparison.
The reached releases then precede the actual verifier RET. -/
def ThroughStack (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (capacity : Nat) (items : Items) (s : State)
    (post : State → Prop) : Prop :=
  ∃ start back, CheckedTrace p s start ∧ start.pc = base + 750 ∧
    StackDeleted p live response base sp array capacity items start back ∧ Returns p back post

/-- The published status and selected verdict survive the full
stack destructor. The verifier returns to its caller with all other
live reads outside the verifier's outputs unchanged. -/
theorem returnStackDecision (env : Cleanup p remaining base sp fs canary ret r s.mem)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span remaining (r 9) 4)
    (frame : Span live sp 2640) (sub : ∀ a, remaining a → live a)
    (stack : MainStack p live s.mem sp array capacity items)
    (path : CheckedTrace p s t) (entry : t.pc = base + 750) (thread : t.fsBase = fs)
    (leave : Leaving sp array (stackEnd array items) ok t.regs)
    (route : Routed s.mem t.mem sp (r 9) code)
    (runtime : StackReleases p remaining response base sp array capacity items t) :
    ThroughStack p remaining response base sp array capacity items s
      (Decided r remaining s.mem sp fs ret code ok) := by
  subst fs
  obtain ⟨limit, data⟩ := stack.routed route slot frame fun nz => (keep nz).mono sub
  obtain ⟨back, deleted, before, out, trace, stop, step, link, tls, restored, result, same⟩ :=
    finishStack (env.routed path route slot) sub (frame.field 1864 104 (by decide))
      entry leave limit stack.nonempty stack.fits stack.storage.2.2 stack.storage.2.1 data runtime
  refine ⟨t, back, path, entry, deleted, before, out, trace, stop, step, link, tls,
    restored, result, ?_, ?_⟩
  · intro nz
    rw [same _ _ (keep nz) ((slot nz).2.flip.storeField 1864 104 (by decide))]
    exact route.status slot nz
  intro a j span outside
  exact (same a j span (outside.1.storeField 1864 104 (by decide))).trans
    (route.preserved a j outside)

end BtcLean.Impl.ISA.X86.Verify
