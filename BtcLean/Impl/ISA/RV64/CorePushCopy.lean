import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.RV64.CorePushReserve

/-!
  # Copying the signature into its push on RV64

  With enough room the function raises the script size and copies the
  signature byte by byte. An empty signature skips the loop.

  Checked claims:
  * The loop copies every byte once and in order.
  * The size field ends with the new length.
  * The epilogue returns the object and restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r g : Nat → Word}
  {sp cell obj ptr loc guard back : Word} {n k i s : Nat}

/-- The size field counts the new bytes before they arrive. -/
theorem pushCount (code : Linked p m)
    (kept : ∀ j ∈ saved, r j = pushCopy g obj cell loc ptr n k j)
    (read : Span p.readable obj 32) (write : Span p.writable obj 32) (align : obj.toNat % 8 = 0)
    (field : readLE m (obj + 28#64) 4 = word s) (small : s + n < 2 ^ 31) :
    CheckedArrives p ⟨push + 138, r, m⟩ (fun t =>
      t.pc = (if n = 0 then push + 176 else push + 160) ∧
      t.mem = storeLE 4 m (obj + 28#64) (word (s + n)) ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧ t.regs 13 = loc + word n ∧ t.regs 15 = ptr) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := s) (by omega)
  have sign := Counts.signed (n := s) (by omega)
  have sign3 := Counts.signed (n := s + n) (by omega)
  have total : word s + word n = word (s + n) := Counts.add _ _
  have r28 := field_access read align 28#64 4 (by decide) (by decide)
  have w28 := field_access write align 28#64 4 (by decide) (by decide)
  rw [saved_all] at kept
  simp only [pushCopy] at kept
  rv_block code 160
  rv_norm [kept, field, low, sign, sign3, total]
  refine ⟨r28, store_next code ex w28 fun code => ?_⟩
  rv_block code 160
  rv_norm [kept]
  by_cases none : n = 0
  · subst none
    simp only [word, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply], rfl, rfl⟩
  · rw [show (ptr + word n == ptr) = false from X86.Counts.differ ptr (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, none]
    exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply], rfl, rfl⟩

/-- The registers of one loop iteration. -/
private structure Loop (r : Nat → Word) (loc ptr : Word) (n i : Nat) : Prop where
  source : r 15 = ptr + word i
  dest : r 8 = loc + word i
  last : r 13 = loc + word n

/-- The byte loaded into a register is stored unchanged. -/
theorem byte_low (a : Word) : ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- One iteration copies one byte and tests for the end. -/
private theorem copyStep (code : Linked p heap) (reg : Loop r loc ptr n i) (lt : i < n)
    (small : n < 2 ^ 32) (read : Span p.readable ptr n) (write : Span p.writable loc n) :
    CheckedArrives p ⟨push + 160, r, heap⟩ (fun t =>
      t.pc = (if i + 1 = n then push + 176 else push + 160) ∧
      (∃ v : Word, v.truncate 8 = heap (ptr + word i) ∧
        t.mem = storeLE 1 heap (loc + word i) v) ∧
      Loop t.regs loc ptr n (i + 1) ∧
      ∀ j ∈ [2, 9, 18, 19, 20, 21, 22, 23, 3, 4, 24, 25, 26, 27], t.regs j = r j) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨source, dest, last⟩ := reg
  have next : word i + 1#64 = word (i + 1) := Counts.add i 1
  have rd : DataAccess p.readable (ptr + word i) 1 :=
    ⟨Nat.mod_one _, read.field i 1 (by omega)⟩
  have wr : DataAccess p.writable (loc + word i) 1 :=
    ⟨Nat.mod_one _, write.field i 1 (by omega)⟩
  rv_block code
  rv_norm [source, dest, next]
  refine ⟨rd, store_next code ex wr fun code => ?_⟩
  rv_block code
  rv_norm [last, bne, same_place loc (i := n) (j := i + 1) (by omega) (by omega)]
  refine ⟨_, .refl, ?_, ⟨_, byte_low _, rfl⟩, ⟨rfl, rfl, last⟩, by simp [put_apply]⟩
  by_cases h : i + 1 = n
  · simp [h]
  · simp [h, Ne.symm h]

/-- From a nonempty range the loop reaches +176 with a complete copy. -/
theorem pushLoop (code : Linked p m) (source : r 15 = ptr) (dest : r 8 = loc)
    (last : r 13 = loc + word n) (pos : 0 < n) (small : n < 2 ^ 32)
    (read : Span p.readable ptr n) (write : Span p.writable loc n)
    (apart : DisjointRead loc n ptr n) :
    CheckedArrives p ⟨push + 160, r, m⟩ (fun t => t.pc = push + 176 ∧
      ByteCopy m t.mem loc ptr n n ∧
      ∀ j ∈ [2, 9, 18, 19, 20, 21, 22, 23, 3, 4, 24, 25, 26, 27], t.regs j = r j) := by
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨push + 160, r, m⟩ t ∧
      t.pc = (if i = n then push + 176 else push + 160) ∧
      ByteCopy m t.mem loc ptr n i ∧ Loop t.regs loc ptr n i ∧
      ∀ j ∈ [2, 9, 18, 19, 20, 21, 22, 23, 3, 4, 24, 25, 26, 27], t.regs j = r j by
    obtain ⟨t, path, pc, copied, -, kept⟩ := this n le_rfl
    exact ⟨t, path, pc.trans (ite_eq_left rfl), copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, .start,
      ⟨by simp [source, word], by simp [dest, word], last⟩, fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, heap⟩, path, pc, copied, reg, kept⟩ := ih (by omega)
    obtain rfl : c = push + 160 := pc.trans (ite_eq_right (by omega))
    obtain ⟨t, step, pc', ⟨v, value, mem⟩, reg', kept'⟩ :=
      copyStep (code.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) reg (by omega) small read write
    refine ⟨t, path.trans step, pc', ?_, reg', fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

/-- The epilogue returns the object. -/
theorem pushLeave (code : Linked p m) (room : Room p 4224 128 0 sp) (top : r 2 = sp)
    (kept : ∀ j ∈ [18, 21, 3, 4, 24, 25, 26, 27], r j = pushCopy g obj cell loc ptr n k j)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4224) 4352 cell guard)
    (slots : Slots m sp (pushSaved g guard back)) (even : back.toNat % 2 = 0) :
    CheckedArrives p ⟨push + 176, r, m⟩ (fun t => t.pc = back ∧ t.regs 2 = sp + 128#64 ∧
      (∀ j ∈ saved, t.regs j = g j) ∧ t.mem = m ∧ t.regs 10 = obj) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  simp only [Slots, pushSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at slots
  obtain ⟨s40, s56, s64, s72, s80, s88, s96, s104, s112, s120, -⟩ := slots
  have s2 := seen.read
  simp only [List.forall_mem_cons, pushCopy] at kept
  obtain ⟨k18, k21, k3, k4, k24, k25, k26, k27, -⟩ := kept
  rv_walk code ex room [top, k18, k21, s40, s56, s64, s72, s80, s88, s96, s104, s112, s120,
    seen.value]
  exact ⟨_, .refl, even_link even, rfl, by simp [saved, put_apply, k3, k4, k24, k25, k26, k27],
    rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
