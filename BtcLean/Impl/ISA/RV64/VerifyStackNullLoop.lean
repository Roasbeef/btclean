import BtcLean.Impl.ISA.RV64.VerifyNullTailReturn

/-!
  # The RV64 destructor loop with a trailing empty slot

  The end pointer includes the null header. Keep it fixed across
  all earlier deletes and follow the final null branch separately.

  Checked claims:
  * The linked loop releases the occupied payloads in order.
  * The last pointer is tested without a delete and the array is then released.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

/-- A pending suffix with a trailing empty slot releases only
the non-null payloads, the last header array and no other buffer.
The caller recovers the stored verdict and all protected bytes. -/
theorem Pending.finishNull
    (h : Pending p (withRegion live array (24 * capacity)) s.mem slot ((ptr, bytes) :: rest))
    (tail : NullTail p (withRegion live array (24 * capacity)) s.mem
      (stackEnd slot ((ptr, bytes) :: rest)))
    (env : Cleanup p live base sp guard canary r s.mem)
    (bounds : ArrayBounds s.mem sp array capacity)
    (slots : Heap.Fresh live p.readable p.writable 0 0 array (24 * capacity))
    (path : CheckedArrives p s (SelectedPayload base sp guard verdict slot
      (stackEnd slot ((ptr, bytes) :: rest) + 24) ptr r s.mem))
    (runtime : StackReleases p live response base sp array capacity ((ptr, bytes) :: rest) s) :
    ∃ back, StackDeleted p live response base sp array capacity ((ptr, bytes) :: rest) s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  induction rest generalizing slot ptr bytes s
  all_goals
    rw [StackReleases] at runtime
    obtain ⟨t, drop, pc, leave, cur, stop, keep⟩ :=
      releaseSelected env path h.access.2.1 h.entries.head.1.2.2 h.owned.head.2.1.1
        (runtime.1 h.owned.head.2.1.2.2)
    have kept : Tokenizer.Keeps live s.mem t.mem := fun a ha => keep a (.inl (.inl ha))
    have after := env.after kept
    have fields := bounds.after env.frame.2 kept
    have next := h.after keep
    have releases := runtime.2 t drop pc
    have final := tail.after (heap := t.mem) (fun a ha => keep a (.inl ha))
    rw [stackEnd_cons] at stop final
  case nil =>
    rw [show stackEnd (slot + 24) [] = slot + 24 by simp [stackEnd, word]] at final stop
    obtain ⟨back, deleted, before, out, trace, ret, step, link, restore, result, same⟩ :=
      final.finish after fields slots pc leave cur stop releases
    exact ⟨back, by rw [StackDeleted]; exact ⟨t, drop, deleted⟩,
      before, out, trace, ret, step, link, restore, result,
      fun a ha => (same a ha).trans (kept a ha)⟩
  case cons item rest ih =>
    obtain ⟨address, data⟩ := item
    obtain ⟨u, trace, target, same, held, atSlot, endAt, payload⟩ :=
      destroyNext after.code.1 leave cur stop (next.beforeNull final)
        next.access.1 next.entries.head.1.1 after.code.2.1
    rw [ite_eq_right next.owned.head.2.1.1] at target
    rw [← pc] at trace
    obtain ⟨back, deleted, before, out, run, ret, step, link, restore, result, keptAfter⟩ :=
      ih next final after fields ⟨u, trace, target, same, held, atSlot, endAt, payload⟩ releases
    exact ⟨back, by rw [StackDeleted]; exact ⟨t, drop, deleted⟩,
      before, out, run, ret, step, link, restore, result,
      fun a ha => (keptAfter a ha).trans (kept a ha)⟩

end BtcLean.Impl.ISA.RV64.Verify
