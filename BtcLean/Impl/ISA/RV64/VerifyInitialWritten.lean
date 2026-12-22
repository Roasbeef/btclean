import BtcLean.Impl.ISA.RV64.VerifyInitialStack

/-!
  # Preserving filled and empty slots across the locking call

  Checked claims:
  * Neither fill nor the status write changes the mixed stack.
  * Each slot remains separate from all caller storage.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop} {sp canary array : Word}
  {capacity : Nat}
variable {m heap : Memory} {items : Items}

/-- The outer array cannot overlap any original live range. -/
theorem ItemStack.apart {a : Word} {n : Nat}
    (h : ItemStack p live m sp array capacity items) (span : Span live a n) :
    DisjointRead a n array (24 * capacity) :=
  (h.slots.apart (prior items span)).flip

private theorem ItemStack.after (h : ItemStack p live m sp array capacity items)
    (frame : Keeps sp 56 104 m heap)
    (outside : ∀ a n, (∀ b k, Span live b k → DisjointRead b k a n) →
      readLE heap a n = readLE m a n) :
    ItemStack p live heap sp array capacity items := by
  have finish := h.header.2.1
  have endAt := h.header.2.2
  rw [BitVec.add_assoc] at finish endAt
  refine { h with
    header := ⟨(frame 56 (by decide) (by decide)).trans h.header.1, ?_, ?_⟩
    entries := h.entries.after (headersOfReads ?_)
      (h.owned.protectedReads fun a n _ gap => outside a n gap) }
  · rw [BitVec.add_assoc]
    exact (frame 64 (by decide) (by decide)).trans finish
  · rw [BitVec.add_assoc]
    exact (frame 72 (by decide) (by decide)).trans endAt
  intro i k fit
  exact outside _ _ fun _ _ span => (h.apart span).field i k (fit.trans
    (Nat.mul_le_mul_left _ h.fits))

/-- The fills and flag write before the second interpreter call
preserve the allocated slots, their payloads and the outer vector. -/
theorem ItemStack.written (h : ItemStack p live m sp array capacity items)
    (change : Written r sp canary m heap)
    (frame : Span live sp 720) (inside : Span live (child sp) 1744)
    (status : r 15 ≠ 0 → Span live (r 15) 4) :
    ItemStack p live heap sp array capacity items :=
  h.after change.2.1 fun a n gap =>
    change.1 a n ⟨gap _ _ frame, gap _ _ inside, fun nz => gap _ _ (status nz)⟩

end BtcLean.Impl.ISA.RV64.Verify
