import BtcLean.Impl.ISA.Core.StackItemsBackedFrame
import BtcLean.Impl.ISA.X86.VerifyNullMainFirst

/-!
  # Releasing the x86-64 key between two empty items

  The signature and false result contribute to the stack depth
  without requiring a payload delete. The release list names just
  the key, while the array delete still uses its full capacity.

  Checked claims:
  * The checked loop skips both null pointers and releases the key.
  * The array release and verifier RET preserve the caller's result.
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

/-- With a nonempty key between two null headers the verifier
deletes the key and array, then restores the caller and returns. -/
theorem finishMiddleNull (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 750) (state : Leaving sp array (array + 72) ok s.regs)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (storage : Eval.Payload.Initial.Entries p live s.mem array capacity [(0, []), (address, bytes)])
    (nonzero : address ≠ 0)
    (room : 3 ≤ capacity) (spills : Span live (sp + 1864#64) 104)
    (empty : readLE s.mem (array + 48) 8 = 0)
    (runtime : StackReleases p live response base sp array capacity
      [(address, bytes)] s) :
    ∃ back, StackDeleted p live response base sp array capacity
        [(address, bytes)] s back ∧
      Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
        t.regs 0 = answer ok ∧ Retained live sp s.mem t.mem) := by
  obtain ⟨data, owned, slots⟩ := storage
  have pos : 0 < bytes.length := by
    cases bytes with
    | nil => exact (nonzero (owned.null _ (by simp))).elim
    | cons => simp
  have fit := slots.2.2.2.1
  have away := (slots.apart (prior _ spills)).flip
  have read : UserSpan p.readable array (24 * capacity) := slots.1.2.1
  have area := regionSpan live fit.le
  have pending : Pending p (withRegion live array (24 * capacity)) sp s.mem
      (array + 24) [(address, bytes)] := by
    refine ⟨⟨pos, (owned.extended slots).tail.head pos, .nil⟩, data.tail, ?_,
      read.field 24 24 (by omega), area.field 24 24 (by omega),
      away.field 24 24 (by omega), ?_⟩
    · change (array + 24).toNat + 24 < 2 ^ 64
      rw [BitVec.toNat_add]
      change (array.toNat + 24) % 2 ^ 64 + 24 < 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    intro a bs member
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    exact ((owned.tail.fresh (by simp) pos).apart spills).flip
  have block : DataAllocation live p array (24 * capacity) :=
    restrictFresh slots fun _ hx => .inl hx
  have first := pending.afterInitialNull env pc state (by simp)
    (by simp) (by simpa using read.field 0 24 (by omega)) data.head.1.1
  obtain ⟨b, second, step, fs, endAt, item, g, two, _, arrayRelease⟩ :=
    pending.releaseBefore env first runtime
  have gap := away.field 48 8 (by omega)
  have tail : readLE b.mem (array + 48) 8 = 0 :=
    (two _ _ (prior _ (area.field 48 8 (by omega))) gap).trans empty
  have stopped : Leaving sp array (array + 24 + 24 + 24) ok b.regs := by
    rw [BitVec.add_assoc array, BitVec.add_assoc array]
    exact endAt
  have last : readLE b.mem (array + 24 + 24) 8 = 0 := by rw [BitVec.add_assoc]; exact tail
  have load : UserSpan p.readable (array + 24 + 24) 8 := by
    rw [BitVec.add_assoc]
    exact read.field 48 8 (by omega)
  have keptLive : Retained live sp s.mem b.mem :=
    fun a k span gap => two a k (span.mono fun _ hx => .inl (.inl hx)) gap
  have capacityAt := (keptLive.slot env.frame 2000#64 (by decide) (by decide)).trans limit
  obtain ⟨back, done, before, final, run, decode, retStep, link, thread, regs, value, kept⟩ :=
    g.finishNull step stopped item load last capacityAt block arrayRelease
  refine ⟨back, ?_, before, final, run, decode, retStep, link, thread.trans fs,
    regs, value, fun a n span gap => (kept a n span gap).trans (keptLive a n span gap)⟩
  rw [StackDeleted]
  exact ⟨b, second, done⟩

end BtcLean.Impl.ISA.X86.Verify
