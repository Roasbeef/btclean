import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.StackBlock

/-!
  # The stack that one RV64 routine may use

  A routine writes its frame and the stack used by its calls. It also reads
  the arguments above the frame. All of these lie at fixed distances from
  its stack pointer.

  Checked claims:
  * Comparing offsets decides whether an access is permitted and aligned.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)

/-- `depth` bytes below the aligned stack pointer and `size` bytes above
it are writable. Another `above` bytes are readable. -/
structure Room (p : Permissions) (depth size above : Nat) (sp : Word) : Prop where
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The whole range can be read. -/
  read : Span p.readable (sp - BitVec.ofNat 64 depth) (depth + size + above)
  /-- The routine's part can be written. -/
  write : Span p.writable (sp - BitVec.ofNat 64 depth) (depth + size)

variable {p : Permissions} {depth size above : Nat} {sp : Word}

private theorem rebase (sp o : Word) (depth : Nat) :
    sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (o + BitVec.ofNat 64 depth).toNat = sp + o := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm o, ← BitVec.add_assoc (-BitVec.ofNat 64 depth), BitVec.add_left_neg,
    BitVec.zero_add]

/-- A range inside the block is readable. -/
theorem Room.span (h : Room p depth size above sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 depth).toNat + n ≤ depth + size + above) :
    Span p.readable (sp + o) n :=
  rebase sp o depth ▸ h.read.field _ n fit

/-- A range inside the routine's part is writable. -/
theorem Room.own (h : Room p depth size above sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 depth).toNat + n ≤ depth + size) : Span p.writable (sp + o) n :=
  rebase sp o depth ▸ h.write.field _ n fit

/-- An aligned offset gives an aligned address. -/
theorem Room.even (h : Room p depth size above sp) (o : Word) (n : Nat)
    (part : n ∣ 16 ∧ o.toNat % n = 0) : (sp + o).toNat % n = 0 := by
  have one : n ∣ sp.toNat := part.1.trans (Nat.dvd_of_mod_eq_zero h.aligned)
  have two : n ∣ o.toNat := Nat.dvd_of_mod_eq_zero part.2
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_zero_of_dvd
    ((Nat.dvd_mod_iff (part.1.trans (by decide))).mpr (Nat.dvd_add one two))

/-- An aligned slot inside the block can be loaded. -/
theorem Room.load (h : Room p depth size above sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 depth).toNat + n ≤ depth + size + above)
    (part : n ∣ 16 ∧ o.toNat % n = 0) : DataAccess p.readable (sp + o) n :=
  ⟨h.even o n part, h.span o n fit⟩

/-- An aligned slot in the routine's part can be stored. -/
theorem Room.store (h : Room p depth size above sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 depth).toNat + n ≤ depth + size)
    (part : n ∣ 16 ∧ o.toNat % n = 0) : DataAccess p.writable (sp + o) n :=
  ⟨h.even o n part, h.own o n fit⟩

/-- The slot at the stack pointer itself can be stored. -/
theorem Room.storeTop (h : Room p depth size above sp) (n : Nat)
    (fit : (0 + BitVec.ofNat 64 depth).toNat + n ≤ depth + size) (part : n ∣ 16) :
    DataAccess p.writable sp n := by
  simpa using h.store 0 n fit ⟨part, by simp⟩

/-- The slot at the stack pointer itself can be loaded. -/
theorem Room.loadTop (h : Room p depth size above sp) (n : Nat)
    (fit : (0 + BitVec.ofNat 64 depth).toNat + n ≤ depth + size + above) (part : n ∣ 16) :
    DataAccess p.readable sp n := by
  simpa using h.load 0 n fit ⟨part, by simp⟩

/-- Every listed slot of the routine's part is writable. -/
theorem Room.spots {os : List (Word × Nat)} (h : Room p depth size above sp)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size) :
    ∀ q ∈ StackBlock.spots sp os, Span p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact h.own o.1 o.2 (fit o own)

/-- A field of an object at an address divisible by eight can be accessed. -/
theorem field_access {permit : Word → Prop} {a : Word} {k : Nat} (h : Span permit a k)
    (even : a.toNat % 8 = 0) (o : Word) (n : Nat) (fit : o.toNat + n ≤ k)
    (part : n ∣ 8 ∧ o.toNat % n = 0) : DataAccess permit (a + o) n := by
  refine ⟨?_, ?_⟩
  · have one : n ∣ a.toNat := part.1.trans (Nat.dvd_of_mod_eq_zero even)
    have two : n ∣ o.toNat := Nat.dvd_of_mod_eq_zero part.2
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_zero_of_dvd
      ((Nat.dvd_mod_iff (part.1.trans (by decide))).mpr (Nat.dvd_add one two))
  · have := h.field o.toNat n fit
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- So can its first field. -/
theorem first_access {permit : Word → Prop} {a : Word} {k : Nat} (h : Span permit a k)
    (even : a.toNat % 8 = 0) (n : Nat) (fit : n ≤ k) (part : n ∣ 8) : DataAccess permit a n := by
  simpa using field_access h even 0 n (by simpa using fit) ⟨part, by simp⟩

/-- A shorter range is accessible too. -/
theorem span_head {permit : Word → Prop} {a : Word} {k n : Nat} (h : Span permit a k)
    (le : n ≤ k) : Span permit a n :=
  ⟨by have := h.1; omega, fun i lt => h.2 i (by omega)⟩

/-- Two ranges at fixed distances from one base do not overlap. -/
theorem apart_offsets {sp a b : Word} {n k : Nat}
    (fit : n ≤ (b - a).toNat ∧ (b - a).toNat + k ≤ 2 ^ 64) : Apart (sp + a, n) (sp + b, k) := by
  have := Apart.behind (a := sp + a) (n := k) (k := n) (b - a) fit.1 fit.2
  rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.sub_add_cancel] at this
  exact this.symm

end BtcLean.Impl.ISA.RV64.CoreSpend
