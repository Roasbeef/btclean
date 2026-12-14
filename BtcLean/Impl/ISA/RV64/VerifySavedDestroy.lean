import BtcLean.Impl.ISA.RV64.VerifyVerdict

/-!
  # Destroying the saved RV64 numeric stack

  Checked claims:
  * The first delete releases the saved one-byte payload.
  * After advancing the cursor by one element, the second delete
    releases the 24-byte vector. Both calls preserve the verdict.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf fresh dst ptr : Word}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- For a single saved number the verifier calls sized delete with
the saved payload and its computed byte size. The next link is 402. -/
theorem dropSavedPayload (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict dst (dst + 24) 24 regs)
    (read : Span p.readable dst 24) (aligned : dst.toNat % 8 = 0)
    (value : readLE m dst 8 = ptr) (limit : readLE m (dst + 16) 8 = ptr + 1)
    (nz : ptr ≠ 0) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 380, regs, m⟩ (fun t =>
      DeleteAt base 402 ptr 1 m t ∧ Cursors r sp guard verdict dst (dst + 24) 24 t.regs ∧
      t.regs 8 = dst) := by
  obtain ⟨leaving, start, finish, size⟩ := state
  rv_block mapped
  rw [finish, start, ite_eq_right (by simp)]
  rv_block mapped
  rw [value, ite_eq_right (by simpa using nz)]
  have first : DataAccess p.readable dst 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  refine ⟨first, ?_⟩
  rv_block mapped
  rw [limit, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, ⟨?_, rfl, rfl, rfl, rfl⟩, ⟨?_, start, finish, size⟩, rfl⟩
  · simp only [BitVec.reduceAdd]
    exact Guard.aligned_add ex.1 (by decide)
  · exact leaving

/-- The saved stack has no further element. The verifier releases
its entire 24-byte allocation with the link to the main destructor. -/
theorem dropSavedHeader (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict dst (dst + 24) 24 regs)
    (item : regs 8 = dst) (nz : dst ≠ 0) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 402, regs, m⟩ (fun t =>
      DeleteAt base 424 dst 24 m t ∧ Leaving r sp guard verdict t.regs) := by
  obtain ⟨leaving, start, finish, size⟩ := state
  rv_block mapped
  rw [item, finish, ite_eq_right (by simp)]
  rv_block mapped
  rw [start, ite_eq_right (by simpa using nz)]
  rv_block mapped
  refine ⟨_, .refl, ⟨?_, rfl, start, size, rfl⟩, ?_⟩
  · simp only [BitVec.reduceAdd]
    exact Guard.aligned_add ex.1 (by decide)
  · exact leaving

end BtcLean.Impl.ISA.RV64.Verify
