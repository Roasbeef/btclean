import BtcLean.Impl.ISA.RV64.VerifyVerdict

/-!
  # Destroying the saved RV64 stack

  Checked claims:
  * Each allocated payload is released using its own capacity.
  * The checked loop advances to the next header or releases the array.
  * A one-byte number uses a single payload and a 24-byte array.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf fresh dst ptr : Word}
  {live : Word → Prop} {response : State → Option State} {s t : State}

variable {slot last size cap : Word}

/-- The loop releases the current non-null payload with the byte count
computed from its header. The next cursor step resumes at offset 402. -/
theorem dropSavedAt (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict dst last size regs)
    (item : regs 8 = slot) (read : Span p.readable slot 24) (aligned : slot.toNat % 8 = 0)
    (value : readLE m slot 8 = ptr) (limit : readLE m (slot + 16) 8 = ptr + cap)
    (nz : ptr ≠ 0) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 386, regs, m⟩ (fun t =>
      DeleteAt base 402 ptr cap m t ∧ Cursors r sp guard verdict dst last size t.regs ∧
      t.regs 8 = slot) := by
  rv_block mapped
  rw [item, value, ite_eq_right (by simpa using nz)]
  have first : DataAccess p.readable slot 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  refine ⟨first, ?_⟩
  rv_block mapped
  rw [item, limit, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, ⟨?_, rfl, rfl, rfl, rfl⟩, ?_, item⟩
  · simp only [BitVec.reduceAdd]
    exact Guard.aligned_add ex.1 (by decide)
  obtain ⟨leave, start, stop, count⟩ := state
  exact ⟨leave, start, stop, count⟩

/-- With a nonempty saved vector the first release starts at the
array base and uses the byte count from the first payload. -/
theorem dropSavedFirst (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict dst last size regs) (more : dst ≠ last)
    (read : Span p.readable dst 24) (aligned : dst.toNat % 8 = 0)
    (value : readLE m dst 8 = ptr) (limit : readLE m (dst + 16) 8 = ptr + cap)
    (nz : ptr ≠ 0) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 380, regs, m⟩ (fun t =>
      DeleteAt base 402 ptr cap m t ∧ Cursors r sp guard verdict dst last size t.regs ∧
      t.regs 8 = dst) := by
  obtain ⟨leaving, start, finish, count⟩ := state
  rv_block mapped
  rw [finish, start, ite_eq_right (by simpa using Ne.symm more)]
  exact dropSavedAt mapped ⟨leaving, start, finish, count⟩ rfl read aligned value limit nz ex

/-- With another saved element to visit the back edge advances by
one header and the same loop releases the following payload. -/
theorem dropSavedNext (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict dst last size regs) (item : regs 8 = slot)
    (more : slot + 24 ≠ last) (read : Span p.readable (slot + 24) 24)
    (aligned : (slot + 24).toNat % 8 = 0) (value : readLE m (slot + 24) 8 = ptr)
    (limit : readLE m (slot + 24 + 16) 8 = ptr + cap) (nz : ptr ≠ 0)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 402, regs, m⟩ (fun t =>
      DeleteAt base 402 ptr cap m t ∧ Cursors r sp guard verdict dst last size t.regs ∧
      t.regs 8 = slot + 24) := by
  obtain ⟨leaving, start, finish, count⟩ := state
  rv_block mapped
  rw [item, finish, ite_eq_left (by simpa using Ne.symm more)]
  exact dropSavedAt mapped ⟨leaving, start, finish, count⟩ rfl read aligned value limit nz ex

/-- The verifier releases the saved array at its full capacity
when the cursor advances past the final element. -/
theorem dropSavedArray (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict dst (slot + 24) size regs)
    (item : regs 8 = slot) (nz : dst ≠ 0) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 402, regs, m⟩ (fun t =>
      DeleteAt base 424 dst size m t ∧ Leaving r sp guard verdict t.regs) := by
  obtain ⟨leaving, start, finish, count⟩ := state
  rv_block mapped
  rw [item, finish, ite_eq_right (by simp)]
  rv_block mapped
  rw [start, ite_eq_right (by simpa using nz)]
  rv_block mapped
  refine ⟨_, .refl, ⟨?_, rfl, start, count, rfl⟩, ?_⟩
  · simp only [BitVec.reduceAdd]
    exact Guard.aligned_add ex.1 (by decide)
  · exact leaving

/-- For a single saved number the verifier calls sized delete with
the saved payload and its computed byte size. The next link is 402. -/
theorem dropSavedPayload (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict dst (dst + 24) 24 regs)
    (read : Span p.readable dst 24) (aligned : dst.toNat % 8 = 0)
    (value : readLE m dst 8 = ptr) (limit : readLE m (dst + 16) 8 = ptr + 1)
    (nz : ptr ≠ 0) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 380, regs, m⟩ (fun t =>
      DeleteAt base 402 ptr 1 m t ∧ Cursors r sp guard verdict dst (dst + 24) 24 t.regs ∧
      t.regs 8 = dst) :=
  dropSavedFirst mapped state (by simp) read aligned value limit nz ex

/-- The saved stack has no further element. The verifier releases
its entire 24-byte allocation with the link to the main destructor. -/
theorem dropSavedHeader (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict dst (dst + 24) 24 regs)
    (item : regs 8 = dst) (nz : dst ≠ 0) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 402, regs, m⟩ (fun t =>
      DeleteAt base 424 dst 24 m t ∧ Leaving r sp guard verdict t.regs) :=
  dropSavedArray mapped state item nz ex

end BtcLean.Impl.ISA.RV64.Verify
