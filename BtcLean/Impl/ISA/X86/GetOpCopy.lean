import BtcLean.Impl.ISA.Core.Copy
import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The x86-64 payload copy loops

  An index starts at zero and advances once per stored byte. Each
  branch compares it with the payload length.

  Checked claims:
  * The loop for a new allocation copies the payload before testing
    whether the old buffer needs to be released.
  * The loop for an existing buffer copies the payload before updating
    the vector finish.
  * Both loops terminate and leave every disjoint read intact.
  * A supplied map checks each source read and buffer write in both loops.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {base src dst fs : Word} {r : Nat → Word} {n : Nat} {m : Memory}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private def atGrowth (base src dst fs : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (i : Nat) (s : State) : Prop :=
  s.pc = (if n = i then base + 450 else base + 432) ∧ Copy.Prefix m s.mem src dst n i ∧
  s.regs 13 = src ∧ s.regs 0 = dst ∧
  s.regs 2 = word i ∧ s.fsBase = fs ∧
  (∀ j, j ≠ 2 → j ≠ 1 → s.regs j = r j)

/-- The growth loop copies exactly the payload into the new buffer,
checking every byte load and store against the supplied map. -/
theorem copyGrowthWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (readable : Need mode (fun a => UserSpan a.readable src n))
    (writable : Need mode (fun a => UserSpan a.writable dst n))
    (f : Flags) (image : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead dst n base coreAMD64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (source : r 13 = src) (dest : r 0 = dst) (zero : r 2 = 0)
    (limit : r 15 = word n) :
    ArrivesWith mode ⟨base + 432, r, f, m, fs⟩ fun t =>
      t.pc = base + 450 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 2 = word n ∧ t.fsBase = fs ∧
      ∀ j, j ≠ 2 → j ≠ 1 → t.regs j = r j := by
  let inv := atGrowth base src dst fs n r m
  have first : inv 0 ⟨base + 432, r, f, m, fs⟩ := by
    refine ⟨(ite_eq_right (by omega : n ≠ 0)).symm, Copy.start, source, dest, zero, rfl, ?_⟩
    intros; rfl
  have next : ∀ i, i < n → ∀ t, inv i t → ArrivesWith mode t (inv (i + 1)) := by
    rintro i hi ⟨pc, a, flags, heap, seg⟩ state
    obtain ⟨whereAt, progress, read, write, idx, segment, regs⟩ := state
    dsimp only at whereAt progress read write idx segment regs
    rw [ite_eq_right (by omega : n ≠ i)] at whereAt
    subst pc seg
    have stop : a 15 = word n :=
      (regs _ (by decide) (by decide)).trans limit
    have hm := progress.1.mapped safe image
    have after := progress.advance apart bound hi
    have updated := after.1.mapped safe image
    x86_block hm
    simp only [zeroAdd, addZero, read, write, idx]
    refine ⟨fun a h => (readable a h).field i 1 hi,
      fun a h => (writable a h).field i 1 hi, ?_⟩
    x86_block updated
    rw [stop, idx, Copy.succWord]
    refine ArrivesWith.refl ?_ ⟨?_, after, read, write, rfl, rfl, ?_⟩
    · intro p hp
      dsimp only
      split
      · exact ((ex p hp).2 432 (by decide +kernel)).1
      · exact ((ex p hp).2 450 (by decide +kernel)).1
    · dsimp only
      by_cases done : n = i + 1
      · rw [ite_eq_left done]
        rw [ite_eq_right (by simp [done])]
        rfl
      · rw [ite_eq_right done]
        have ne := mt (Copy.word_eq bound hi).mp done
        rw [ite_eq_left (by simpa using ne)]
        rfl
    · intro j count value
      simp [put_apply, count, value, regs j count value]
  have loop : ArrivesWith mode ⟨base + 432, r, f, m, fs⟩ (inv n) := by
    cases mode with
    | none => exact Copy.run (rel := fun s t => step s = some t) inv _ first next
    | some p =>
      exact ⟨((ex p rfl).2 432 (by decide +kernel)).1,
        Copy.run (rel := CheckedStep p) inv _ first fun i hi t h => (next i hi t h).2⟩
  apply loop.mono
  rintro t ⟨pc, copied, _, _, atEnd, seg, saved⟩
  rw [ite_eq_left rfl] at pc
  exact ⟨pc, copied, atEnd, seg, saved⟩

/-- The new buffer receives every byte of a positive-length push.
The reader reaches the old pointer test with all disjoint reads intact. -/
theorem copyGrowth (f : Flags) (image : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead dst n base coreAMD64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (source : r 13 = src) (dest : r 0 = dst) (zero : r 2 = 0)
    (limit : r 15 = word n) :
    Arrives ⟨base + 432, r, f, m, fs⟩ fun t =>
      t.pc = base + 450 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 2 = word n ∧ t.fsBase = fs ∧
      ∀ j, j ≠ 2 → j ≠ 1 → t.regs j = r j :=
  copyGrowthWithAccess (mode := none) (by simp [Need]) (by simp [Need]) (by simp [Need])
    f image safe apart bound pos source dest zero limit

private def atReuse (base src dst fs : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (i : Nat) (s : State) : Prop :=
  s.pc = (if n = i then base + 657 else base + 640) ∧ Copy.Prefix m s.mem src dst n i ∧
  s.regs 8 = src ∧ s.regs 1 = dst ∧
  s.regs 0 = word i ∧ s.fsBase = fs ∧
  (∀ j, j ≠ 0 → j ≠ 2 → s.regs j = r j)

/-- The reuse loop copies exactly the payload into the original buffer,
checking every byte load and store against the supplied map. -/
theorem copyReuseWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (readable : Need mode (fun a => UserSpan a.readable src n))
    (writable : Need mode (fun a => UserSpan a.writable dst n))
    (f : Flags) (image : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead dst n base coreAMD64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (source : r 8 = src) (dest : r 1 = dst) (zero : r 0 = 0)
    (limit : r 9 = word n) :
    ArrivesWith mode ⟨base + 640, r, f, m, fs⟩ fun t =>
      t.pc = base + 657 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 0 = word n ∧ t.fsBase = fs ∧
      ∀ j, j ≠ 0 → j ≠ 2 → t.regs j = r j := by
  let inv := atReuse base src dst fs n r m
  have first : inv 0 ⟨base + 640, r, f, m, fs⟩ := by
    refine ⟨(ite_eq_right (by omega : n ≠ 0)).symm, Copy.start, source, dest, zero, rfl, ?_⟩
    intros; rfl
  have next : ∀ i, i < n → ∀ t, inv i t → ArrivesWith mode t (inv (i + 1)) := by
    rintro i hi ⟨pc, a, flags, heap, seg⟩ state
    obtain ⟨whereAt, progress, read, write, idx, segment, regs⟩ := state
    dsimp only at whereAt progress read write idx segment regs
    rw [ite_eq_right (by omega : n ≠ i)] at whereAt
    subst pc seg
    have stop : a 9 = word n :=
      (regs _ (by decide) (by decide)).trans limit
    have hm := progress.1.mapped safe image
    have after := progress.advance apart bound hi
    have updated := after.1.mapped safe image
    x86_block hm
    simp only [zeroAdd, addZero, read, write, idx]
    refine ⟨fun a h => (readable a h).field i 1 hi,
      fun a h => (writable a h).field i 1 hi, ?_⟩
    x86_block updated
    rw [stop, idx, Copy.succWord]
    refine ArrivesWith.refl ?_ ⟨?_, after, read, write, rfl, rfl, ?_⟩
    · intro p hp
      dsimp only
      split
      · exact ((ex p hp).2 640 (by decide +kernel)).1
      · exact ((ex p hp).2 657 (by decide +kernel)).1
    · dsimp only
      by_cases done : n = i + 1
      · rw [ite_eq_left done]
        rw [ite_eq_right (by simp [done])]
        rfl
      · rw [ite_eq_right done]
        have ne := mt (Copy.word_eq bound hi).mp done
        rw [ite_eq_left (by simpa using ne)]
        rfl
    · intro j count value
      simp [put_apply, count, value, regs j count value]
  have loop : ArrivesWith mode ⟨base + 640, r, f, m, fs⟩ (inv n) := by
    cases mode with
    | none => exact Copy.run (rel := fun s t => step s = some t) inv _ first next
    | some p =>
      exact ⟨((ex p rfl).2 640 (by decide +kernel)).1,
        Copy.run (rel := CheckedStep p) inv _ first fun i hi t h => (next i hi t h).2⟩
  apply loop.mono
  rintro t ⟨pc, copied, _, _, atEnd, seg, saved⟩
  rw [ite_eq_left rfl] at pc
  exact ⟨pc, copied, atEnd, seg, saved⟩

/-- The existing buffer receives every byte of a positive-length push.
The reader reaches the end-pointer update with all disjoint reads intact. -/
theorem copyReuse (f : Flags) (image : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead dst n base coreAMD64GetOp.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (source : r 8 = src) (dest : r 1 = dst) (zero : r 0 = 0)
    (limit : r 9 = word n) :
    Arrives ⟨base + 640, r, f, m, fs⟩ fun t =>
      t.pc = base + 657 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 0 = word n ∧ t.fsBase = fs ∧
      ∀ j, j ≠ 0 → j ≠ 2 → t.regs j = r j :=
  copyReuseWithAccess (mode := none) (by simp [Need]) (by simp [Need]) (by simp [Need])
    f image safe apart bound pos source dest zero limit

end BtcLean.Impl.ISA.X86.GetOp
