import BtcLean.Impl.ISA.X86.VerifyStackNull

/-!
  # The two nonempty vectors ahead of a null result

  The payload destructor advances across the original signature
  and key. Its stopping pointer also counts the null result,
  which remains in the occupied array during both releases.

  Checked claims:
  * A release with a separately tracked stopping address retains
    the rest of the pending payloads and the entire array.
  * The checked loads select both nonempty vectors in order.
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
  {base sp fs canary ret array slot ptr stop address : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {rest : Items} {bytes others : List UInt8}

/-- One nonnull payload is deleted without moving the loop end.
The caller keeps the array and every subsequent payload. -/
theorem Pending.releaseBefore (h : Pending p (withRegion live array (24 * capacity)) sp s.mem
      slot ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (path : CheckedArrives p s (SelectedPayload base sp s.fsBase array stop slot ptr ok s.mem))
    (runtime : StackReleases p live response base sp array capacity ((ptr, bytes) :: rest) s) :
    ∃ t, ViaDelete p (withItems (withRegion live array (24 * capacity)) rest)
        response base sp 798 ptr (word bytes.length) s t ∧
      t.pc = base + 798 ∧ t.fsBase = s.fsBase ∧
      Leaving sp array stop ok t.regs ∧ t.regs 14 = slot ∧
      Cleanup p live base sp t.fsBase canary ret r t.mem ∧
      Retained (withItems (withRegion live array (24 * capacity)) rest) sp s.mem t.mem ∧
      Pending p (withRegion live array (24 * capacity)) sp t.mem (slot + 24) rest ∧
      StackReleases p live response base sp array capacity rest t := by
  obtain ⟨t, via, pc, thread, held, cur, next, retained⟩ :=
    releaseAt (protect := withItems (withRegion live array (24 * capacity)) rest)
      env (fun _ hx => .inl (.inl hx)) h.access.1 h.entries.head.1.2.2 h.owned.head.2.1.1
      path (runtime.1 h.owned.head.2.1.2.2)
  exact ⟨t, via, pc, thread, held, cur, next, retained, h.after retained, runtime.2 t via pc⟩

/-- The checked entry tests the first nonnull pointer with the
physical occupied end counting the later null header. -/
theorem Pending.firstBefore (h : Pending p keep sp s.mem array ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 750) (state : Leaving sp array stop ok s.regs)
    (more : array ≠ stop) :
    CheckedArrives p s (SelectedPayload base sp s.fsBase array stop array ptr ok s.mem) := by
  obtain ⟨loc, regs, flags, heap, tls⟩ := s
  dsimp only at pc state h env
  subst loc
  have load := destroyFirst (f := flags) (fs := tls) env.code.1 state more
    h.access.1 h.entries.head.1.1 env.code.2.1
  simp only [ite_eq_right h.owned.head.2.1.1] at load
  exact load

/-- The next occupied nonempty payload follows the first return
and reaches its own delete setup with the same stop pointer. -/
theorem Pending.nextBefore (h : Pending p keep sp s.mem (slot + 24) ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 798) (leave : Leaving sp array stop ok s.regs)
    (cursor : s.regs 14 = slot) (more : slot + 24 ≠ stop) :
    CheckedArrives p s
      (SelectedPayload base sp s.fsBase array stop (slot + 24) ptr ok s.mem) := by
  have step := env.advanceSlot pc leave cursor more
    (by simpa using h.access.1.field 0 8 (by decide)) h.entries.head.1.1
  simp only [ite_eq_right h.owned.head.2.1.1] at step
  exact step

end BtcLean.Impl.ISA.X86.Verify
