import BtcLean.Impl.ISA.RV64.CorePushReserve

/-!
  # The length bytes of the signature push on RV64

  A signature of more than 75 bytes gets one or two length bytes behind
  the opcode. A single byte goes through prevector::insert. Two bytes are
  stored directly.

  Checked claims:
  * One length byte waits on the stack for its insertion.
  * Two length bytes fit in the inline script and end up behind the opcode.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Counts.low Counts.value Counts.signed Counts.distance StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell obj vec ptr : Word} {n : Nat}

/-- One length byte is inserted at the end. -/
theorem pushLength (code : Linked p m) (room : Room p 4224 128 0 sp) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = pushLive g vec obj cell j)
    (access : DataAccess p.readable (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word 1) (head : Span p.readable vec 16)
    (align : vec.toNat % 8 = 0)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n) :
    CheckedArrives p ⟨push + 250, r, m⟩ (fun t => ∃ heap,
      Calling sp (pushLive g vec obj cell) heap insert (push + 288) t ∧
      t.regs 10 = obj ∧ t.regs 11 = obj + word 1 ∧ t.regs 12 = sp + 29#64 ∧
      heap (sp + 29#64) = .ofNat 8 n ∧ Changes (spots sp [(29, 1)]) m heap) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have v0 := first_access head align 8 (by decide) (by decide)
  have v8 := field_access head align 8#64 8 (by decide) (by decide)
  rw [show word 1 = 1#64 from rfl] at *
  have low1 : BitVec.signExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
  have wide1 : (1#64 : Word) <<< 32 >>> 32 = 1#64 := by decide
  have live := kept
  rw [saved_all] at live
  simp only [pushLive] at live
  rv_walk code ex room [top, live, first, last, Counts.distance, field, low1, wide1,
    show (1 : Nat) < 28 by decide, show ¬28 < 1 by decide]
  refine ⟨_, .refl, _, ⟨?_, rfl, rfl, top, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · simp [saved, put_apply, pushLive, live]
  · simp [storeLE, word]
  · rv_spots

/-- Registers S1, S3 and S4 hold values that the function no longer needs. -/
def pushBusy (g : Nat → Word) (a b c : Word) : Nat → Word
  | 9 => a
  | 19 => b
  | 20 => c
  | j => g j

/-- The copy sets these registers again. -/
theorem pushCopy_busy (a b c loc : Word) (k : Nat) :
    pushCopy (pushBusy g a b c) obj cell loc ptr n k = pushCopy g obj cell loc ptr n k := by
  funext j
  unfold pushCopy
  split <;> first | rfl | (unfold pushBusy; split <;> simp_all)

/-- Two length bytes have room behind the opcode. -/
theorem pushWide (code : Linked p m) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = pushLive g vec obj cell j)
    (access : DataAccess p.readable (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word 1) (head : Span p.readable vec 16)
    (align : vec.toNat % 8 = 0) (small : n < 2 ^ 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n) :
    CheckedArrives p ⟨push + 380, r, m⟩ (fun t =>
      Calling sp (pushLive (pushBusy g (obj + 1#64) (word n) (word n)) vec obj cell) m
        (HeapService.move).base (push + 440) t ∧
        t.regs 12 = 0) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have v0 := first_access head align 8 (by decide) (by decide)
  have v8 := field_access head align 8#64 8 (by decide) (by decide)
  rw [show word 1 = 1#64 from rfl] at *
  have low1 : BitVec.signExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
  have wide1 : (1#64 : Word) <<< 32 >>> 32 = 1#64 := by decide
  have half : word n <<< 48 >>> 48 = word n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Counts.value (by omega),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_shiftRight]
  rw [saved_all] at kept
  simp only [pushLive] at kept
  rv_block code
  rv_norm [kept, first, last, Counts.distance, field, low1, half,
    show ¬28 < 1 by decide]
  refine ⟨v0, v8, access, ?_⟩
  rv_block code
  rv_norm [kept, low1, wide1, show BitVec.signExtend 64 (BitVec.truncate 32 3#64) = 3#64 by decide,
    show ¬28 < 3 by decide]
  rv_block code
  rv_norm [kept]
  refine ⟨_, .refl, ⟨?_, rfl, rfl, top, ?_⟩, rfl⟩
  · dsimp only; decide
  · simp [saved, put_apply, pushLive, pushBusy, kept, BitVec.add_comm]

/-- The size and both bytes are stored. -/
theorem pushWideStore (code : Linked p m)
    (kept : ∀ j ∈ saved,
      r j = pushLive (pushBusy g (obj + 1#64) (word n) (word n)) vec obj cell j)
    (read : Span p.readable obj 32) (write : Span p.writable obj 32) (align : obj.toNat % 8 = 0)
    (field : readLE m (obj + 28#64) 4 = word 1) :
    CheckedArrives p ⟨push + 440, r, m⟩ (fun t => t.pc = push + 82 ∧ t.regs 2 = r 2 ∧
      t.mem = storeLE 1 (storeLE 1 (storeLE 4 m (obj + 28#64) 3#64) (obj + 1#64) (word n))
        (obj + 2#64) (word n >>> 8) ∧
      ∀ j ∈ saved, t.regs j =
        pushLive (pushBusy g (obj + 1#64) (word n) (word n >>> 8)) vec obj cell j) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  rw [show word 1 = 1#64 from rfl] at *
  have r28 := field_access read align 28#64 4 (by decide) (by decide)
  have w28 := field_access write align 28#64 4 (by decide) (by decide)
  have w1 := field_access write align 1#64 1 (by decide) (by decide)
  have w2 := field_access write align 2#64 1 (by decide) (by decide)
  rw [saved_all] at kept
  simp only [pushLive, pushBusy] at kept
  rv_block code
  rv_norm [kept, field, show BitVec.signExtend 64 (BitVec.truncate 32 1#64) = 1#64 by decide,
    show BitVec.signExtend 64 (BitVec.truncate 32 3#64) = 3#64 by decide]
  refine ⟨r28, store_next code ex w28 fun code => ?_⟩
  rv_block code
  rv_norm [kept]
  refine store_next code ex w1 fun code => ?_
  rv_block code
  rv_norm [kept]
  refine store_next code ex w2 fun code => ?_
  rv_block code 82
  exact ⟨_, .refl, rfl, rfl, rfl, by simp [saved, put_apply, pushLive, pushBusy, kept]⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
