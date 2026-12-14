import BtcLean.Impl.ISA.X86.VerifyStackLoop

/-!
  # The x86-64 verifier return after a nonempty main stack

  The caller has routed the verdict and skipped the empty saved
  stack. During cleanup the runtime need retain only the remaining
  caller storage, the array and the suffix of payloads.

  Checked claims:
  * The first checked load selects the oldest stack item.
  * The actual return follows one reached delete per payload and one array delete.
  * The size of the final delete includes all unused capacity.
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
  {rest : Items} {bytes : List UInt8}

/-- The nonempty array leads from the initial comparison to the
first payload delete with the original array bounds and verdict. -/
theorem Pending.first (h : Pending p keep sp s.mem array ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 750)
    (state : Leaving sp array (stackEnd array ((ptr, bytes) :: rest)) ok s.regs) :
    CheckedArrives p s (SelectedPayload base sp s.fsBase array
      (stackEnd array ((ptr, bytes) :: rest)) array ptr ok s.mem) := by
  obtain ⟨loc, regs, flags, heap, tls⟩ := s
  dsimp only at pc state h env
  subst loc
  have load := destroyFirst (f := flags) (fs := tls) env.code.1 state h.access.2
    h.access.1 h.entries.head.1.1 env.code.2.1
  simp only [ite_eq_right h.owned.head.2.1.1] at load
  exact load

/-- The linked main stack destructor releases all nonempty payloads
in push order, deletes the array at capacity and returns the chosen
Boolean. Caller reads outside the spill and link survive. -/
theorem finishStack {items : Items} {remaining : Word → Prop}
    (env : Cleanup p remaining base sp s.fsBase canary ret r s.mem)
    (sub : ∀ a, remaining a → live a) (spills : Span live (sp + 1864#64) 104)
    (pc : s.pc = base + 750) (state : Leaving sp array (stackEnd array items) ok s.regs)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (nonempty : items ≠ []) (fits : items.length ≤ capacity)
    (slots : DataAllocation (withItems live items) p array (24 * capacity))
    (owned : Owned live (fun a => a.toNat < 2 ^ 47 ∧ p.readable a)
      (fun a => a.toNat < 2 ^ 47 ∧ p.writable a) items)
    (data : Contents s.mem array items)
    (runtime : StackReleases p remaining response base sp array capacity items s) :
    ∃ back, StackDeleted p remaining response base sp array capacity items s back ∧
      Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
        t.regs 0 = answer ok ∧ Retained remaining sp s.mem t.mem) := by
  have fit := slots.2.2.2.1
  have bound : 0 + 24 * items.length ≤ 24 * capacity := by omega
  have away := (slots.apart (prior items spills)).flip
  have read : UserSpan p.readable array (24 * capacity) := slots.1.2.1
  have pending : Pending p (withRegion remaining array (24 * capacity)) sp s.mem array items :=
    ⟨(owned.extended slots).restrict (fun a h => h.imp_left (sub a)), data, by omega,
      by simpa using read.field 0 _ bound,
      by simpa using (regionSpan remaining fit.le).field 0 _ bound,
      by simpa using away.field 0 _ bound,
      fun _ _ member => ((owned.fresh member).apart spills).flip⟩
  have block : DataAllocation remaining p array (24 * capacity) :=
    restrictFresh slots fun a h => .inl (sub a h)
  obtain _ | ⟨⟨ptr, bytes⟩, rest⟩ := items
  · exact (nonempty rfl).elim
  exact pending.finish env limit block (pending.first env pc state) runtime

end BtcLean.Impl.ISA.X86.Verify
