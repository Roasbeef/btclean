import BtcLean.Impl.ISA.Core.Copy
import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The RV64 payload copy loops

  Two advancing pointers carry the position through the source and
  destination. A branch compares the destination with its limit.

  Checked claims:
  * The loop for a new allocation copies the payload before testing
    whether the old buffer needs to be released.
  * The loop for an existing buffer copies the payload before updating
    the vector finish.
  * Both loops terminate and leave every disjoint read intact.
  * A supplied permission map checks each source read and buffer write.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base src dst : Word} {r : Nat → Word} {n : Nat} {m : Memory}

private theorem back (x : Word) : x + (1 + -1) = x := by simp

private def atGrowth (base src dst : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (i : Nat) (s : State) : Prop :=
  s.pc = (if n = i then base + 350 else base + 334) ∧ Copy.Prefix m s.mem src dst n i ∧
  s.regs 9 = src + word i ∧ s.regs 15 = dst + word i ∧
  (∀ j, j ≠ 9 → j ≠ 15 → j ≠ 14 → s.regs j = r j)

/-- The new buffer receives the exact payload, with instruction and
data permissions checked whenever a map is supplied. -/
theorem copyGrowthWithAccess {mode : Option Permissions}
    (image : Mapped base coreRV64GetOp m)
    (safe : DisjointRead dst n base coreRV64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (readable : Need mode (fun p => Span p.readable src n))
    (writable : Need mode (fun p => Span p.writable dst n))
    (source : r 9 = src) (dest : r 15 = dst)
    (limit : r 11 = dst + word n) :
    ArrivesWith mode ⟨base + 334, r, m⟩ fun t =>
      t.pc = base + 350 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 9 = src + word n ∧ t.regs 15 = dst + word n ∧
      ∀ j, j ≠ 9 → j ≠ 15 → j ≠ 14 → t.regs j = r j := by
  let inv := atGrowth base src dst n r m
  have first : inv 0 ⟨base + 334, r, m⟩ := by
    refine ⟨(ite_eq_right (by omega : n ≠ 0)).symm, Copy.start, ?_, ?_, ?_⟩
    · simpa [word] using source
    · simpa [word] using dest
    · intros; rfl
  have next : ∀ i, i < n → ∀ t, inv i t → ArrivesWith mode t (inv (i + 1)) := by
    rintro i hi ⟨pc, a, heap⟩ state
    obtain ⟨whereAt, progress, read, write, regs⟩ := state
    dsimp only at whereAt progress read write regs
    rw [ite_eq_right (by omega : n ≠ i)] at whereAt
    subst pc
    have stop : a 11 = dst + word n :=
      (regs _ (by decide) (by decide) (by decide)).trans limit
    have hm := progress.1.mapped safe image
    have after := progress.advance apart bound hi
    have updated := after.1.mapped safe image
    rv_block hm
    rw [read, write, back]
    refine ⟨fun p hp => ⟨Nat.mod_one _, (readable p hp).field i 1 (by omega)⟩,
      fun p hp => ⟨Nat.mod_one _, (writable p hp).field i 1 (by omega)⟩, ?_⟩
    rv_block updated
    rw [stop, Copy.succWord]
    refine ⟨_, .refl, ?_, after, rfl, rfl, ?_⟩
    · dsimp only
      by_cases done : n = i + 1
      · rw [ite_eq_left done]
        rw [ite_eq_right (by simp [done])]
        rfl
      · rw [ite_eq_right done]
        have ne := mt (Copy.ptr_eq dst bound hi).mp done
        rw [ite_eq_left (by simpa using ne)]
        rfl
    · intro j s d v
      simp [put_apply, s, d, v, regs j s d v]
  obtain ⟨t, path, pc, copied, srcEnd, dstEnd, saved⟩ :=
    Copy.run (n := n) (rel := PathStep mode) inv _ first next
  rw [ite_eq_left rfl] at pc
  exact ⟨t, path, pc, copied, srcEnd, dstEnd, saved⟩

/-- The new buffer receives every byte of a positive-length push.
The reader reaches the old pointer test with all disjoint reads intact. -/
theorem copyGrowth (image : Mapped base coreRV64GetOp m)
    (safe : DisjointRead dst n base coreRV64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (source : r 9 = src) (dest : r 15 = dst)
    (limit : r 11 = dst + word n) :
    Arrives ⟨base + 334, r, m⟩ fun t =>
      t.pc = base + 350 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 9 = src + word n ∧ t.regs 15 = dst + word n ∧
      ∀ j, j ≠ 9 → j ≠ 15 → j ≠ 14 → t.regs j = r j :=
  copyGrowthWithAccess (mode := none) image safe apart bound pos
    (by simp [Need]) (by simp [Need]) (by simp [Need]) source dest limit

/-- The new buffer receives every payload byte on a finite path
with executable code, readable input and writable output. -/
theorem checkedCopyGrowth {perm : Permissions}
    (image : Mapped base coreRV64GetOp m)
    (safe : DisjointRead dst n base coreRV64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (ex : TextAccess perm base coreRV64GetOp.size)
    (readable : Span perm.readable src n) (writable : Span perm.writable dst n)
    (source : r 9 = src) (dest : r 15 = dst)
    (limit : r 11 = dst + word n) :
    CheckedArrives perm ⟨base + 334, r, m⟩ fun t =>
      t.pc = base + 350 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 9 = src + word n ∧ t.regs 15 = dst + word n ∧
      ∀ j, j ≠ 9 → j ≠ 15 → j ≠ 14 → t.regs j = r j :=
  copyGrowthWithAccess (mode := some perm) image safe apart bound pos
    (Need.some.mpr ex) (Need.some.mpr readable) (Need.some.mpr writable) source dest limit

private def atReuse (base src dst : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (i : Nat) (s : State) : Prop :=
  s.pc = (if n = i then base + 508 else base + 492) ∧ Copy.Prefix m s.mem src dst n i ∧
  s.regs 14 = src + word i ∧ s.regs 15 = dst + word i ∧
  (∀ j, j ≠ 14 → j ≠ 15 → j ≠ 10 → s.regs j = r j)

/-- The existing buffer receives the exact payload, with instruction and
data permissions checked whenever a map is supplied. -/
theorem copyReuseWithAccess {mode : Option Permissions}
    (image : Mapped base coreRV64GetOp m)
    (safe : DisjointRead dst n base coreRV64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (readable : Need mode (fun p => Span p.readable src n))
    (writable : Need mode (fun p => Span p.writable dst n))
    (source : r 14 = src) (dest : r 15 = dst)
    (limit : r 11 = dst + word n) :
    ArrivesWith mode ⟨base + 492, r, m⟩ fun t =>
      t.pc = base + 508 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 14 = src + word n ∧ t.regs 15 = dst + word n ∧
      ∀ j, j ≠ 14 → j ≠ 15 → j ≠ 10 → t.regs j = r j := by
  let inv := atReuse base src dst n r m
  have first : inv 0 ⟨base + 492, r, m⟩ := by
    refine ⟨(ite_eq_right (by omega : n ≠ 0)).symm, Copy.start, ?_, ?_, ?_⟩
    · simpa [word] using source
    · simpa [word] using dest
    · intros; rfl
  have next : ∀ i, i < n → ∀ t, inv i t → ArrivesWith mode t (inv (i + 1)) := by
    rintro i hi ⟨pc, a, heap⟩ state
    obtain ⟨whereAt, progress, read, write, regs⟩ := state
    dsimp only at whereAt progress read write regs
    rw [ite_eq_right (by omega : n ≠ i)] at whereAt
    subst pc
    have stop : a 11 = dst + word n :=
      (regs _ (by decide) (by decide) (by decide)).trans limit
    have hm := progress.1.mapped safe image
    have after := progress.advance apart bound hi
    have updated := after.1.mapped safe image
    rv_block hm
    rw [read, write, back]
    refine ⟨fun p hp => ⟨Nat.mod_one _, (readable p hp).field i 1 (by omega)⟩,
      fun p hp => ⟨Nat.mod_one _, (writable p hp).field i 1 (by omega)⟩, ?_⟩
    rv_block updated
    rw [stop, Copy.succWord]
    refine ⟨_, .refl, ?_, after, rfl, rfl, ?_⟩
    · dsimp only
      by_cases done : n = i + 1
      · rw [ite_eq_left done]
        rw [ite_eq_right (by simp [done])]
        rfl
      · rw [ite_eq_right done]
        have ne := mt (Copy.ptr_eq dst bound hi).mp done
        rw [ite_eq_left (by simpa using ne)]
        rfl
    · intro j s d v
      simp [put_apply, s, d, v, regs j s d v]
  obtain ⟨t, path, pc, copied, srcEnd, dstEnd, saved⟩ :=
    Copy.run (n := n) (rel := PathStep mode) inv _ first next
  rw [ite_eq_left rfl] at pc
  exact ⟨t, path, pc, copied, srcEnd, dstEnd, saved⟩

/-- The existing buffer receives every byte of a positive-length push.
The reader reaches the end-pointer update with all disjoint reads intact. -/
theorem copyReuse (image : Mapped base coreRV64GetOp m)
    (safe : DisjointRead dst n base coreRV64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (source : r 14 = src) (dest : r 15 = dst)
    (limit : r 11 = dst + word n) :
    Arrives ⟨base + 492, r, m⟩ fun t =>
      t.pc = base + 508 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 14 = src + word n ∧ t.regs 15 = dst + word n ∧
      ∀ j, j ≠ 14 → j ≠ 15 → j ≠ 10 → t.regs j = r j :=
  copyReuseWithAccess (mode := none) image safe apart bound pos
    (by simp [Need]) (by simp [Need]) (by simp [Need]) source dest limit

/-- The existing buffer receives every payload byte on a finite path
with executable code, readable input and writable output. -/
theorem checkedCopyReuse {perm : Permissions}
    (image : Mapped base coreRV64GetOp m)
    (safe : DisjointRead dst n base coreRV64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (ex : TextAccess perm base coreRV64GetOp.size)
    (readable : Span perm.readable src n) (writable : Span perm.writable dst n)
    (source : r 14 = src) (dest : r 15 = dst)
    (limit : r 11 = dst + word n) :
    CheckedArrives perm ⟨base + 492, r, m⟩ fun t =>
      t.pc = base + 508 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 14 = src + word n ∧ t.regs 15 = dst + word n ∧
      ∀ j, j ≠ 14 → j ≠ 15 → j ≠ 10 → t.regs j = r j :=
  copyReuseWithAccess (mode := some perm) image safe apart bound pos
    (Need.some.mpr ex) (Need.some.mpr readable) (Need.some.mpr writable) source dest limit

end BtcLean.Impl.ISA.RV64.GetOp
