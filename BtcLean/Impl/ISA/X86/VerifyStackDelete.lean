import BtcLean.Impl.ISA.X86.VerifyStackCursor

/-!
  # One x86-64 payload delete

  The checked caller may overwrite the 104-byte area containing
  its spill and return link. The runtime may reuse the released
  payload. The entire array and every later payload remain protected.

  Checked claims:
  * Each nonempty item has one reached sized delete.
  * The resumed caller can read the intact suffix at the next slot.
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

/-- The caller's spills and the runtime response retain all headers
and payload bytes of the remaining suffix. -/
theorem Pending.after (h : Pending p keep sp m slot ((ptr, bytes) :: rest))
    (kept : Retained (withItems keep rest) sp m out) :
    Pending p keep sp out (slot + 24) rest := by
  have fit := h.fits
  rw [List.length_cons] at fit
  have step : (slot + 24).toNat = slot.toNat + 24 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (show slot.toNat + 24 < 2 ^ 64 by omega)
  have bound : 24 + 24 * rest.length ≤ 24 * ((ptr, bytes) :: rest).length := by
    rw [List.length_cons]
    omega
  have space := h.held.field 24 _ bound
  have gap := h.apart.field 24 _ bound
  have saved (a data) (member : (a, data) ∈ rest) :=
    h.separate a data (List.mem_cons_of_mem _ member)
  refine ⟨h.owned.tail, h.entries.tail.after (headersOfReads ?_) ?_, by omega,
    h.read.field 24 _ bound, space, gap, saved⟩
  · intro i k hi
    exact kept _ _ ((prior rest space).field i k hi) (gap.field i k hi)
  intro a data member i hi
  exact Heap.Preserved.byte kept (h.owned.tail.span member) (saved _ _ member) hi

/-- The checked delete requests occur in push order followed by a
single delete of the array at its full allocated size. -/
def StackDeleted (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (capacity : Nat) : Items → State → State → Prop
  | [], s, back => ViaDelete p live response base sp 836 array (word (24 * capacity)) s back
  | (ptr, bytes) :: rest, s, back =>
    ∃ t, ViaDelete p (withItems (withRegion live array (24 * capacity)) rest)
      response base sp 798 ptr (word bytes.length) s t ∧
      StackDeleted p live response base sp array capacity rest t back

/-- An ABI response is required only at a checked request to the
linked sized delete. -/
def DeleteResponse (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp link ptr size : Word) (s : State) : Prop :=
  ∀ call, Request p base sp link ptr size s call →
    ∃ back, response call = some back ∧ GetOp.Resumes live call back

/-- Each caller must establish that the released storage is outside
the protected ranges. Only reached requests and their actual
responses give rise to another runtime obligation. -/
def StackReleases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (capacity : Nat) : Items → State → Prop
  | [], s => Span (fun x => ¬live x) array (24 * capacity) →
    DeleteResponse p live response base sp 836 array (word (24 * capacity)) s
  | (ptr, bytes) :: rest, s =>
    let protect := withItems (withRegion live array (24 * capacity)) rest
    (Span (fun x => ¬protect x) ptr bytes.length →
      DeleteResponse p protect response base sp 798 ptr (word bytes.length) s) ∧
    ∀ t, ViaDelete p protect response base sp 798 ptr (word bytes.length) s t →
      t.pc = base + 798 → StackReleases p live response base sp array capacity rest t

/-- The reached delete uses the current pointer and exact length.
It returns to the increment with the same array bounds, saved
verdict, caller frame and remaining vectors. -/
theorem Pending.release (h : Pending p (withRegion live array (24 * capacity)) sp s.mem
      slot ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (path : CheckedArrives p s (SelectedPayload base sp s.fsBase array
      (stackEnd slot ((ptr, bytes) :: rest)) slot ptr ok s.mem))
    (runtime : StackReleases p live response base sp array capacity ((ptr, bytes) :: rest) s) :
    ∃ t, ViaDelete p (withItems (withRegion live array (24 * capacity)) rest)
        response base sp 798 ptr (word bytes.length) s t ∧
      t.pc = base + 798 ∧ t.fsBase = s.fsBase ∧
      Leaving sp array (stackEnd (slot + 24) rest) ok t.regs ∧ t.regs 14 = slot ∧
      Cleanup p live base sp t.fsBase canary ret r t.mem ∧ Retained live sp s.mem t.mem ∧
      Pending p (withRegion live array (24 * capacity)) sp t.mem (slot + 24) rest ∧
      StackReleases p live response base sp array capacity rest t := by
  obtain ⟨_, ⟨loc, regs, flags, heap, tls⟩, load, dest, thread, same, leave, cursor, data⟩ := path
  dsimp only at dest thread same leave cursor data
  subst loc tls heap
  obtain ⟨_, _, more, args, bp, start, last, result, idx⟩ :=
    dropPayloadAt (f := flags) (fs := s.fsBase) env.code.1 env.write leave cursor data
      h.access.1 h.entries.head.1.2.2 env.target env.code.2.1
  obtain ⟨t, via, pc, thread, held, cur, next, retained⟩ :=
    env.releaseLive (protect := withItems (withRegion live array (24 * capacity)) rest)
      (fun _ hx => .inl (.inl hx)) (load.trans more) args bp start last result
      idx h.owned.head.2.1.1 (runtime.1 h.owned.head.2.1.2.2)
  rw [stackEnd_cons] at held
  exact ⟨t, via, pc, thread, held, cur, next,
    fun _ _ span sep => retained _ _ (span.mono fun _ hx => .inl (.inl hx)) sep,
    h.after retained, runtime.2 t via pc⟩

end BtcLean.Impl.ISA.X86.Verify
