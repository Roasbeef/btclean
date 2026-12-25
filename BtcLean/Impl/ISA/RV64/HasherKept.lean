import BtcLean.Impl.ISA.RV64.HasherEnv

/-!
  # The saved values in the frame of a hashing routine

  A prologue saves the callee-saved registers that the routine uses and
  the stack guard. The body never writes these slots again, so the
  epilogue finds them unchanged.

  Checked claims:
  * Writes outside the slots preserve every saved value.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The frame ranges that must survive until the return. The table gives
the offset of each saved register, and the guard is at `own`. -/
def slots (table : List (Word × Nat)) (own : Word) : List (Word × Nat) :=
  (own, 8) :: table.map fun q => (q.1, 8)

/-- The registers `r` and the guard are in their slots. -/
structure Kept (table : List (Word × Nat)) (own : Word) (m : Memory) (sp guard : Word)
    (r : Nat → Word) : Prop where
  /-- The registers in their slots. -/
  regs : ∀ q ∈ table, readLE m (sp + q.1) 8 = r q.2
  /-- The stack guard. -/
  guard : readLE m (sp + own) 8 = guard

/-- Writes outside the slots preserve them. -/
theorem Kept.after {table : List (Word × Nat)} {own sp guard : Word} {m heap : Memory}
    {r : Nat → Word} {rs : List (Word × Nat)} (h : Kept table own m sp guard r)
    (keep : Changes rs m heap) (gap : ∀ q ∈ slots table own, Clear rs (sp + q.1) q.2) :
    Kept table own heap sp guard r :=
  ⟨fun q mem => (keep.read (gap (q.1, 8)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, mem, rfl⟩)))).trans (h.regs q mem),
    (keep.read (gap (own, 8) List.mem_cons_self)).trans h.guard⟩

end BtcLean.Impl.ISA.RV64.Hasher
