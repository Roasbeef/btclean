import BtcLean.Impl.ISA.X86.CheckSigPushEnter

/-!
  # Making room for the signature bytes on x86-64

  The opcode and the length are in place. Before the signature itself is
  copied, the object grows if all bytes no longer fit inside it.

  Checked claims:
  * Up to 28 bytes in all stay in the object.
  * Otherwise the object grows to one and a half times the total.
  * In both cases the copy starts right behind the length bytes.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs obj vec ptr loc data : Word} {n k c : Nat}

/-- The registers during the copy of `n` bytes from `ptr` to `loc`. -/
structure PushLive (r : Nat → Word) (obj loc ptr : Word) (n : Nat) : Prop where
  /-- RBX: the object. -/
  obj : r 3 = obj
  /-- RBP: the first new byte. -/
  place : r 5 = loc
  /-- R12: the signature bytes. -/
  first : r 12 = ptr
  /-- R14: their number. -/
  count : r 14 = word n
  /-- R15: their end. -/
  last : r 15 = ptr + word n

/-- The object either has room or grows. -/
theorem pushReserve (code : Linked p m) (room : StackRoom p 4224 80 0 sp) (top : r 4 = sp)
    (dst : r 3 = obj) (sig : r 5 = vec) (access : UserSpan p.readable (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word k) (head : UserSpan p.readable vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n)
    (short : k ≤ 3) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨push + 90, r, f, m, fs⟩ (fun t =>
      k + n ≤ 28 ∧ Calling sp fs t.regs m (HeapService.move).base (push + 150) t ∧
        PushLive t.regs obj (obj + word k) ptr n ∧ t.regs 2 = 0 ∨
      28 < k + n ∧ Calling sp fs t.regs m grow (push + 494) t ∧
        PushLive t.regs obj (word k) ptr n ∧ t.regs 13 = word k ∧ t.regs 7 = obj ∧
        t.regs 6 = word (slack (k + n))) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have v0 : UserSpan p.readable vec 8 := head.head 8 (by decide)
  have v8 : UserSpan p.readable (vec + 8#64) 8 := head.at_ 8 8 (by decide)
  have low := Counts.low (n := k) (by omega)
  have low2 := Counts.low (n := k + n) (by omega)
  have low3 := Counts.low (n := slack (k + n)) (by unfold slack; omega)
  have low4 := Counts.low (n := (k + n) / 2) (by omega)
  have half := Counts.half (n := k + n) (by omega)
  have sum : word ((k + n) / 2) + word (k + n) = word (slack (k + n)) := Counts.add _ _
  have total : word k + word n = word (k + n) := Counts.add _ _
  have value := Counts.value (n := k) (by omega)
  have value2 := Counts.value (n := k + n) (by omega)
  have value3 := Counts.signed (n := n) (by omega)
  have direct := Counts.inline (n := k) (by omega)
  have direct2 := Counts.inline (n := k + n) (by omega)
  x86_steps 2 code ex room [top, dst, sig, first, last, Counts.distance, field, low, low2, value,
    value2, direct, direct2, Counts.low28, total, (by omega : k ≤ 28), decide_true, ↓reduceIte,
    Bool.not_true, Bool.false_eq_true]
  by_cases big : k + n ≤ 28
  · simp only [big, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_walk code ex room [top, dst, value3]
    refine ⟨by dsimp only; decide, _, .refl, .inl ⟨⟨?_, rfl, by rw [linkSlot_eq], ?_,
      fun _ _ => rfl⟩, ⟨?_, ?_, rfl, rfl, rfl⟩, ?_⟩⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply, dst]
    · simp [put_apply, BitVec.add_comm]
    · simp [put_apply]
  · simp only [big, decide_false, Bool.not_false, ↓reduceIte]
    x86_walk code ex room [top, dst, low2, half, low4, sum, low3]
    refine ⟨by dsimp only; decide, _, .refl, .inr ⟨by omega, ⟨?_, rfl, by rw [linkSlot_eq], ?_,
      fun _ _ => rfl⟩, ⟨?_, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply, dst]

/-- After growing the copy starts inside the new block. -/
theorem pushGrown (code : Linked p m) (room : StackRoom p 4224 80 0 sp) (top : r 4 = sp)
    (live : PushLive r obj (word k) ptr n) (length : r 13 = word k)
    (access : UserSpan p.readable obj 32) (block : ScriptBlock m obj data c k)
    (small : n < 2 ^ 30) :
    CheckedArrives p ⟨push + 494, r, f, m, fs⟩ (fun t =>
      Calling sp fs t.regs m (HeapService.move).base (push + 150) t ∧
        PushLive t.regs obj (data + word k) ptr n ∧ t.regs 2 = 0) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨field, ptr, -, fits, big⟩ := block
  obtain ⟨dst, place, first, count, last⟩ := live
  have low := Counts.low (n := k + 29) (by omega)
  have low2 := Counts.low (n := k) (by omega)
  have value := Counts.value (n := k + 29) (by omega)
  have value3 := Counts.signed (n := n) (by omega)
  have direct := Counts.inline (n := k + 29) (by omega)
  have less : word (k + 29) + 18446744073709551587#64 = word k := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have a0 : UserSpan p.readable obj 8 := access.head 8 (by decide)
  have a28 : UserSpan p.readable (obj + 28#64) 4 := access.at_ 28 4 (by decide)
  have large : decide (k + 29 ≤ 28) = false := by simp
  have none : word k + -word k = 0#64 := by
    rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
  x86_walk code ex room [top, dst, field, ptr, low, low2, value, direct, less, length, value3, none,
    count, place, Counts.low28, large, Bool.not_false,
    ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_,
    fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply, dst]
  · simp [put_apply, BitVec.add_comm]
  · simp [put_apply, first]
  · simp [put_apply, count]
  · simp [put_apply, last]
  · simp [put_apply]

end BtcLean.Impl.ISA.X86.CheckSig
