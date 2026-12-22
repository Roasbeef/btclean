import BtcLean.Impl.ISA.RV64.VerifyStackNullLoop

/-!
  # A trailing null item at RV64 verifier cleanup

  A trailing false vector extends the occupied range by one header.
  Capacity can exceed the number of occupied slots.

  Checked claims:
  * The verifier skips the null item and restores the original caller.
  * The only deletes are the allocated payloads and the original header array.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

/-- When the main stack has a nonempty allocated prefix followed
by a null vector, the verifier visits the extra header but only
releases the allocated payloads and the full array. -/
theorem finishStackNullFrom {items : Items}
    (env : Cleanup p live base sp guard canary r s.mem)
    (entry : MainEntry base s) (state : Leaving r sp guard verdict s.regs)
    (stack : Output.Header s.mem (sp + 56) array (stackEnd array items + 24)
      (array + word (24 * capacity)))
    (emptySlot : readLE s.mem (stackEnd array items) 8 = 0)
    (nonempty : items ≠ []) (fits : items.length < capacity)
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
  have offset : (word (24 * items.length)).toNat = 24 * items.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tail : NullTail p (withRegion live array (24 * capacity)) s.mem (stackEnd array items) := by
    refine ⟨?_, (regionSpan live fit.le).field (24 * items.length) 8 (by omega), emptySlot, ?_⟩
    · exact Spend.rvSlot slots.1.2.1 pending.aligned (by omega) (by decide)
        (by rw [offset]; omega)
    rw [stackEnd, BitVec.toNat_add, offset, Nat.mod_eq_of_lt pending.fits]
    omega
  obtain _ | ⟨⟨ptr, bytes⟩, rest⟩ := items
  · exact (nonempty rfl).elim
  exact pending.finishNull tail env ⟨stack.1, cap⟩ (restrictFresh slots (fun _ hx => .inl hx))
    (pending.firstFrom env entry state stack (pending.beforeNull tail)) runtime

/-- With an empty saved stack the main destructor also skips the
last null slot and releases the allocated prefix and its array. -/
theorem finishStackNull {items : Items}
    (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 380) (state : Leaving r sp guard verdict s.regs)
    (empty : s.regs 23 = 0) (finish : s.regs 22 = 0)
    (stack : Output.Header s.mem (sp + 56) array (stackEnd array items + 24)
      (array + word (24 * capacity)))
    (emptySlot : readLE s.mem (stackEnd array items) 8 = 0)
    (nonempty : items ≠ []) (fits : items.length < capacity)
    (slots : Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * capacity))
    (owned : Owned live p.readable p.writable items)
    (data : Contents s.mem array items)
    (runtime : StackReleases p live response base sp array capacity items s) :
    ∃ back, StackDeleted p live response base sp array capacity items s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) :=
  finishStackNullFrom env (.inl ⟨pc, empty, finish⟩) state stack emptySlot nonempty fits
    slots owned data runtime

end BtcLean.Impl.ISA.RV64.Verify
