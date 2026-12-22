import BtcLean.Impl.ISA.RV64.VerifyStackLoop

/-!
  # Returning after the RV64 main stack destructor

  The saved stack is empty or already released. The main stack has a nonempty
  occupied prefix of an array with possibly unused slots. The
  verifier starts at the saved-stack check and reaches the actual
  caller return after the last sized delete.

  Checked claims:
  * The initial load selects the first payload.
  * Every occupied payload is released exactly once in push order.
  * The final array release uses capacity even when depth is smaller.
  * The saved verdict and the caller's protected reads survive.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

/-- After skipping or releasing the saved stack the verifier selects
the first occupied slot and loads the stored end of the main stack. -/
theorem Pending.firstFrom {endPtr : Word}
    (h : Pending p (withRegion live array (24 * capacity)) s.mem
      array ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp guard canary r s.mem)
    (entry : MainEntry base s) (state : Leaving r sp guard verdict s.regs)
    (stack : Output.Header s.mem (sp + 56) array endPtr
      (array + word (24 * capacity))) (more : array ≠ endPtr) :
    CheckedArrives p s (SelectedPayload base sp guard verdict array
      endPtr ptr r s.mem) := by
  obtain ⟨loc, rs, m⟩ := s
  dsimp only [MainEntry] at entry
  dsimp only at state env stack h
  have start : CheckedArrives p ⟨loc, rs, m⟩ (fun t =>
      t.pc = base + 424 ∧ t.mem = m ∧ Leaving r sp guard verdict t.regs) := by
    rcases entry with ⟨pc, empty, finish⟩ | pc <;> subst loc
    · exact skipCopy env.code.1 state empty finish env.code.2.1
    exact ⟨_, .refl, rfl, rfl, state⟩
  obtain ⟨⟨site, regs, out⟩, trace, here, same, held⟩ := start
  dsimp only at here same held
  subst site out
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have last := stack.2.1
  rw [BitVec.add_assoc] at last
  obtain ⟨t, next, dest, mem, leave, cur, stop, value⟩ :=
    destroyFirst env.code.1 env.frame.1 aligned held stack.1 last more h.access.1
      h.entries.head.1.1 env.code.2.1
  rw [ite_eq_right h.owned.head.2.1.1] at dest
  exact ⟨t, trace.trans next, dest, mem, leave, cur, stop, value⟩

/-- An empty saved stack leads to the first occupied slot of the
main stack. The end register receives the stored end, which can
include a final null slot after the allocated prefix. -/
theorem Pending.firstAt {endPtr : Word}
    (h : Pending p (withRegion live array (24 * capacity)) s.mem
      array ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 380) (state : Leaving r sp guard verdict s.regs)
    (empty : s.regs 23 = 0) (finish : s.regs 22 = 0)
    (stack : Output.Header s.mem (sp + 56) array endPtr
      (array + word (24 * capacity))) (more : array ≠ endPtr) :
    CheckedArrives p s (SelectedPayload base sp guard verdict array
      endPtr ptr r s.mem) :=
  h.firstFrom env (.inl ⟨pc, empty, finish⟩) state stack more

/-- An empty saved stack leads to the first occupied slot of the
main stack. The end register receives the end of the prefix. -/
theorem Pending.first (h : Pending p (withRegion live array (24 * capacity)) s.mem
      array ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 380) (state : Leaving r sp guard verdict s.regs)
    (empty : s.regs 23 = 0) (finish : s.regs 22 = 0)
    (stack : Output.Header s.mem (sp + 56) array (stackEnd array ((ptr, bytes) :: rest))
      (array + word (24 * capacity))) :
    CheckedArrives p s (SelectedPayload base sp guard verdict array
      (stackEnd array ((ptr, bytes) :: rest)) ptr r s.mem) :=
  h.firstAt env pc state empty finish stack h.access.2.2

/-- With an empty saved stack and a nonempty main stack, the linked
verifier deletes exactly the occupied payloads and the whole array.
The caller receives the same verdict and all of its protected bytes. -/
theorem finishStack {items : Items}
    (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 380) (state : Leaving r sp guard verdict s.regs)
    (empty : s.regs 23 = 0) (finish : s.regs 22 = 0)
    (stack : Output.Header s.mem (sp + 56) array (stackEnd array items)
      (array + word (24 * capacity)))
    (nonempty : items ≠ []) (fits : items.length ≤ capacity)
    (slots : Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * capacity))
    (owned : Owned live p.readable p.writable items)
    (data : Contents s.mem array items)
    (runtime : StackReleases p live response base sp array capacity items s) :
    ∃ back, StackDeleted p live response base sp array capacity items s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  have fit := slots.2.2.2.1
  have bound : 0 + 24 * items.length ≤ 24 * capacity := by omega
  have pending : Pending p (withRegion live array (24 * capacity)) s.mem array items :=
    ⟨owned.extended slots, data, by have := slots.2.2.1; omega, by omega,
      by simpa using slots.1.2.1.field 0 _ bound,
      by simpa using (regionSpan live fit.le).field 0 _ bound⟩
  have cap := stack.2.2
  rw [BitVec.add_assoc] at cap
  obtain _ | ⟨⟨ptr, bytes⟩, rest⟩ := items
  · exact (nonempty rfl).elim
  exact pending.finish env ⟨stack.1, cap⟩ (restrictFresh slots (fun _ hx => .inl hx))
    (pending.first env pc state empty finish stack) runtime

end BtcLean.Impl.ISA.RV64.Verify
