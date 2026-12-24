import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.X86.Access

/-!
  # The stack that one x86-64 routine may use

  A routine writes its frame and the stack used by its calls. It also
  reads the return link and the arguments above the frame. All of these
  lie at fixed distances from its stack pointer.

  Checked claims:
  * Comparing offsets decides whether an access is permitted.
  * An aligned slot stays aligned at every multiple of sixteen.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- `depth` bytes below the aligned stack pointer and `size` bytes above
it are writable. Another `above` bytes are readable. -/
structure StackRoom (p : Permissions) (depth size above : Nat) (sp : Word) : Prop where
  /-- The stack pointer has SysV alignment. -/
  aligned : sp.toNat % 16 = 0
  /-- The whole range can be read. -/
  read : UserSpan p.readable (sp - BitVec.ofNat 64 depth) (depth + size + above)
  /-- The routine's part can be written. -/
  write : UserSpan p.writable (sp - BitVec.ofNat 64 depth) (depth + size)

variable {p : Permissions} {depth size above : Nat} {sp : Word}

private theorem rebase (sp o : Word) (depth : Nat) :
    sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (o + BitVec.ofNat 64 depth).toNat = sp + o := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm o, ← BitVec.add_assoc (-BitVec.ofNat 64 depth), BitVec.add_left_neg,
    BitVec.zero_add]

/-- A range inside the block is readable. -/
theorem StackRoom.load (h : StackRoom p depth size above sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 depth).toNat + n ≤ depth + size + above) :
    UserSpan p.readable (sp + o) n :=
  rebase sp o depth ▸ h.read.field _ n fit

/-- A range inside the routine's part is writable. -/
theorem StackRoom.store (h : StackRoom p depth size above sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 depth).toNat + n ≤ depth + size) :
    UserSpan p.writable (sp + o) n :=
  rebase sp o depth ▸ h.write.field _ n fit

/-- The slot at the stack pointer itself is writable. -/
theorem StackRoom.storeTop (h : StackRoom p depth size above sp) (n : Nat)
    (fit : (0 + BitVec.ofNat 64 depth).toNat + n ≤ depth + size) :
    UserSpan p.writable sp n := by
  simpa using h.store 0 n fit

/-- The slot at the stack pointer itself is readable. -/
theorem StackRoom.loadTop (h : StackRoom p depth size above sp) (n : Nat)
    (fit : (0 + BitVec.ofNat 64 depth).toNat + n ≤ depth + size + above) :
    UserSpan p.readable sp n := by
  simpa using h.load 0 n fit

/-- A vector slot stays aligned. -/
theorem StackRoom.vector (h : StackRoom p depth size above sp) (o : Word)
    (even : o.toNat % 16 = 0) : (sp + o).toNat % 16 = 0 := by
  have := h.aligned
  rw [BitVec.toNat_add]
  omega

/-- Every listed slot of the routine's part is writable. -/
theorem StackRoom.spots {os : List (Word × Nat)} (h : StackRoom p depth size above sp)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size) :
    ∀ q ∈ StackBlock.spots sp os, UserSpan p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact h.store o.1 o.2 (fit o own)

end BtcLean.Impl.ISA.X86
