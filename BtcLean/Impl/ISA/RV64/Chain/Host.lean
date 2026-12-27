import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # The surroundings of Core's block validation on RV64

  Every function of Core copies a stack guard into its frame and compares the
  copy before it returns. The program never writes the guard or the pointer
  to it. The code and the replies of the C library change writable bytes only.
  The library contains `memcpy` and `memset`.

  Checked claims:
  * These facts hold after every change of writable bytes.
  * `Host.live`: a pointer to a readable byte is not null.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the pointer to the stack guard. -/
abbrev guardSlot : Word := 13650584#64

/-- The stack guard and the library. `cell` is the address of the guard. -/
structure Host (p : Permissions) (lib : Library) (cell : Word) (m : Memory) : Prop where
  /-- The pointer to the guard can be read. -/
  slot : Shown p.readable 8 (guardSlot, 8)
  /-- The pointer is never written. -/
  slotFixed : Fixed p.writable (guardSlot, 8)
  /-- The pointer leads to the guard. -/
  slotValue : readLE m guardSlot 8 = cell
  /-- The guard can be read. -/
  guard : Shown p.readable 8 (cell, 8)
  /-- The guard is never written. -/
  guardFixed : Fixed p.writable (cell, 8)
  /-- The library changes writable bytes only. -/
  keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem
  /-- The library has the byte functions. -/
  bytes : lib.Covers (byteLibrary p)
  /-- Nothing is mapped at the null address. -/
  null : ¬p.readable 0#64

variable {p : Permissions} {lib : Library} {cell a : Word} {m heap : Memory}

/-- The facts survive changes of writable bytes. -/
theorem Host.frozen (h : Host p lib cell m) (keep : Frozen p m heap) : Host p lib cell heap := by
  refine { h with slotValue := ?_ }
  rw [← h.slotValue]
  have same (i : Nat) (lt : i < 8) : heap (guardSlot + BitVec.ofNat 64 i) =
      m (guardSlot + BitVec.ofNat 64 i) := keep _ (h.slotFixed _ (hits_offset lt))
  simp only [readLE, same _ (by decide : 0 < 8), same _ (by decide : 1 < 8),
    same _ (by decide : 2 < 8), same _ (by decide : 3 < 8), same _ (by decide : 4 < 8),
    same _ (by decide : 5 < 8), same _ (by decide : 6 < 8), same _ (by decide : 7 < 8)]

/-- A pointer to a readable byte is not null. -/
theorem Host.live (h : Host p lib cell m) (shown : Shown p.readable 1 (a, 1)) : a ≠ 0#64 := by
  rintro rfl
  exact h.null (shown.read.2 0 Nat.one_pos)

end BtcLean.Impl.ISA.RV64.Chain
