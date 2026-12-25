import BtcLean.Impl.ISA.RV64.CoreInsertReady
import BtcLean.Impl.ISA.ScriptBlock

/-!
  # The insertion of one script byte on RV64

  The new byte goes to the end, so the shift of the bytes behind it moves
  nothing. Then the length and the byte are stored.

  Checked claims:
  * After a growth the code reads the new block and reaches +58.
  * The shift is a call of memmove with the count zero.
  * Only the length field and the new byte are written.
  * The epilogue restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell obj data back guard src loc place : Word} {n c : Nat}

/-- The grown object always has a block. -/
theorem insertRejoin (code : Linked p m)
    (kept : ∀ j ∈ saved, r j = insertLive g obj src cell place n j)
    (access : Span p.readable obj 32) (even : obj.toNat % 8 = 0)
    (block : ScriptBlock m obj data c n) (short : n < 2 ^ 30) :
    CheckedArrives p ⟨insert + 164, r, m⟩ (fun t => t.pc = insert + 58 ∧ t.mem = m ∧
      t.regs 15 = word n ∧ t.regs 2 = r 2 ∧
      ∀ j ∈ saved, t.regs j = insertLive g obj src cell (data + word n) n j) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨field, ptr, -, fits, small⟩ := block
  have low := Counts.low (n := n + 29) (by omega)
  have value := Counts.value (n := n + 29) (by omega)
  have sign := Counts.signed (n := n + 29) (by omega)
  have sign3 := Counts.signed (n := n) (by omega)
  have less2 : word (n + 29) + 18446744073709551587#64 = word n := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have a0 := first_access access even 8 (by decide) (by decide)
  have a28 := field_access access even 28#64 4 (by decide) (by decide)
  rw [saved_all] at kept
  simp only [insertLive] at kept
  rv_block code 58
  rv_norm [kept, field, low, value, sign, Nat.not_le.mpr (by omega : 28 < n + 29)]
  refine ⟨a28, ?_⟩
  rv_block code 58
  rv_norm [kept, ptr]
  refine ⟨a0, ?_⟩
  rv_block code 58
  rv_norm [kept, less2, low, sign3]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, by simp [saved, put_apply, insertLive, kept]⟩

/-- The shift moves nothing. -/
theorem insertShift (code : Linked p m) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = insertLive g obj src cell place n j) (length : r 15 = word n) :
    CheckedArrives p ⟨insert + 58, r, m⟩ (fun t =>
      Calling sp (insertLive g obj src cell place n) m (HeapService.move).base (insert + 76) t ∧
        t.regs 12 = 0) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  rw [saved_all] at kept
  simp only [insertLive] at kept
  rv_block code
  rv_norm [kept, length, BitVec.add_right_neg]
  refine ⟨_, .refl, ⟨?_, rfl, rfl, top, ?_⟩, rfl⟩
  · dsimp only; decide
  · simp [saved, put_apply, insertLive, kept]

/-- The length and the byte are stored. -/
theorem insertStore (code : Linked p m)
    (kept : ∀ j ∈ saved, r j = insertLive g obj src cell loc c j)
    (write : Span p.writable obj 32) (read : Span p.readable obj 32) (even : obj.toNat % 8 = 0)
    (byte : Span p.readable src 1) (new : Span p.writable loc 1)
    (field : readLE m (obj + 28#64) 4 = word n) (small : n + 1 < 2 ^ 31) :
    CheckedArrives p ⟨insert + 76, r, m⟩ (fun t => t.pc = insert + 90 ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧ ∃ v : Word,
      v.truncate 8 = storeLE 4 m (obj + 28#64) (word (n + 1)) src ∧
      t.mem = storeLE 1 (storeLE 4 m (obj + 28#64) (word (n + 1))) loc v) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have sign := Counts.signed (n := n) (by omega)
  have sign1 := Counts.signed (n := n + 1) (by omega)
  have next : word n + 1#64 = word (n + 1) := Counts.add n 1
  have r28 := field_access read even 28#64 4 (by decide) (by decide)
  have w28 := field_access write even 28#64 4 (by decide) (by decide)
  rw [saved_all] at kept
  simp only [insertLive] at kept
  rv_block code 90
  rv_norm [kept, field, low, sign, sign1, next]
  refine ⟨r28, store_next code ex w28 fun code => ?_⟩
  rv_block code 90
  rv_norm [kept]
  refine ⟨⟨by simp [Nat.mod_one], byte⟩, store_next code ex ⟨by simp [Nat.mod_one], new⟩
    fun code => ?_⟩
  exact ⟨_, .refl, rfl, by simp [saved, put_apply], _, by simp [readLE], rfl⟩

/-- The epilogue returns with the caller's registers. -/
theorem insertLeave (code : Linked p m) (room : Room p 4160 64 0 sp) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = insertLive g obj src cell place n j)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4160) 4224 cell guard)
    (slots : Slots m sp (insertSaved g guard back)) (even : back.toNat % 2 = 0) :
    CheckedArrives p ⟨insert + 90, r, m⟩ (fun t => t.pc = back ∧ t.regs 2 = sp + 64#64 ∧
      (∀ j ∈ saved, t.regs j = g j) ∧ t.mem = m) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  simp only [Slots, insertSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at slots
  obtain ⟨s8, s16, s24, s32, s40, s48, s56, -⟩ := slots
  have s2 := seen.read
  rw [saved_all] at kept
  simp only [insertLive] at kept
  rv_walk code ex room [top, kept, s8, s16, s24, s32, s40, s48, s56, seen.value]
  exact ⟨_, .refl, even_link even, rfl, by simp [saved, put_apply, kept], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
