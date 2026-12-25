import BtcLean.Impl.ISA.RV64.CoreHeapCall
import BtcLean.Impl.ISA.RV64.CorePushEnter
import BtcLean.Impl.ISA.ScriptBlock

/-!
  # Room for the signature bytes on RV64

  Behind the length bytes the function makes room for the whole
  signature. The code for this step occurs twice, once behind an opcode
  that holds the length and once behind a single length byte.

  Checked claims:
  * An inline script with room keeps its place.
  * Otherwise the object grows by one call of change_capacity.
  * In both cases the shift behind the end moves nothing.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open X86 (Counts.low Counts.value Counts.signed Counts.add Counts.distance)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell obj vec ptr data : Word} {n k c : Nat}

/-- The callee-saved registers during the copy of `n` bytes from `ptr` to
`loc`. The script had `k` bytes before. -/
def pushCopy (g : Nat → Word) (obj cell loc ptr : Word) (n k : Nat) : Nat → Word
  | 8 => loc
  | 9 => ptr
  | 18 => obj
  | 19 => word n
  | 20 => word k
  | 21 => cell
  | 22 => word n
  | 23 => ptr + word n
  | j => g j

/-- The two outcomes: the shift behind an inline script, or the call that
grows the object. -/
def Reserved (g : Nat → Word) (m : Memory) (sp cell obj ptr : Word) (n k : Nat) (t : State) :
    Prop :=
  k + n ≤ 28 ∧ Calling sp (pushCopy g obj cell (obj + word k) ptr n k) m
      (HeapService.move).base (push + 138) t ∧ t.regs 12 = 0 ∨
    28 < k + n ∧ Calling sp (pushCopy g obj cell (word k) ptr n k) m grow (push + 490) t ∧
      t.regs 10 = obj ∧ t.regs 11 = word (slack (k + n))

/-- The object either has room or grows. Both copies of the code agree. -/
theorem pushReserve (code : Linked p m) (site : Word) (known : site = 82 ∨ site = 288)
    (top : r 2 = sp) (kept : ∀ j ∈ saved, r j = pushLive g vec obj cell j)
    (access : DataAccess p.readable (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word k) (head : Span p.readable vec 16)
    (align : vec.toNat % 8 = 0)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n)
    (short : k ≤ 3) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨push + site, r, m⟩ (Reserved g m sp cell obj ptr n k) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have v0 := first_access head align 8 (by decide) (by decide)
  have v8 := field_access head align 8#64 8 (by decide) (by decide)
  have low := Counts.low (n := k) (by omega)
  have value := Counts.value (n := k) (by omega)
  have value2 := Counts.value (n := k + n) (by omega)
  have sign := Counts.signed (n := k) (by omega)
  have sign1 := Counts.signed (n := n) (by omega)
  have sign2 := Counts.signed (n := k + n) (by omega)
  have sign3 := Counts.signed (n := slack (k + n)) (by unfold slack; omega)
  have wide := shifts (n := k) (by omega)
  have total : word k + word n = word (k + n) := Counts.add _ _
  have sum : word ((k + n) / 2) + word (k + n) = word (slack (k + n)) := Counts.add _ _
  have half := half_word (n := k + n) (by omega)
  rw [saved_all] at kept
  simp only [pushLive] at kept
  rcases known with rfl | rfl
  all_goals
    rv_block code
    rv_norm [kept, first, last, field, Counts.distance, low, value, sign, sign1,
      (by omega : k ≤ 28), Nat.not_lt.mpr (by omega : k ≤ 28)]
    refine ⟨v8, v0, access, ?_⟩
    rv_block code
    rv_norm [kept, wide, total, sign2, value2]
    by_cases big : 28 < k + n
    · simp only [big, decide_true, ↓reduceIte]
      rv_block code
      rv_norm [kept, half, sum, sign3]
      refine ⟨_, .refl, .inr ⟨big, ⟨?_, rfl, rfl, top, ?_⟩, rfl, rfl⟩⟩
      · dsimp only; decide
      · simp [saved, put_apply, pushCopy, kept]
    · simp only [big, decide_false, Bool.false_eq_true, ↓reduceIte]
      rv_block code
      rv_norm [kept]
      refine ⟨_, .refl, .inl ⟨by omega, ⟨?_, rfl, rfl, top, ?_⟩, rfl⟩⟩
      · dsimp only; decide
      · simp [saved, put_apply, pushCopy, kept, BitVec.add_comm]

/-- After growing the copy starts inside the new block. -/
theorem pushGrown (code : Linked p m) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = pushCopy g obj cell (word k) ptr n k j)
    (access : Span p.readable obj 32) (align : obj.toNat % 8 = 0)
    (block : ScriptBlock m obj data c k) (short : k ≤ 3) :
    CheckedArrives p ⟨push + 490, r, m⟩ (fun t =>
      Calling sp (pushCopy g obj cell (data + word k) ptr n k) m (HeapService.move).base
        (push + 138) t ∧ t.regs 12 = 0) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨field, at_, -, fits, big⟩ := block
  have low := Counts.low (n := k + 29) (by omega)
  have value := Counts.value (n := k + 29) (by omega)
  have sign := Counts.signed (n := k + 29) (by omega)
  have sign1 := Counts.signed (n := k) (by omega)
  have less : word (k + 29) + 18446744073709551587#64 = word k := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have a0 := first_access access align 8 (by decide) (by decide)
  have a28 := field_access access align 28#64 4 (by decide) (by decide)
  rw [saved_all] at kept
  simp only [pushCopy] at kept
  rv_block code
  rv_norm [kept, field, low, value, sign, (by omega : 28 < k + 29)]
  refine ⟨a28, ?_⟩
  rv_block code
  rv_norm [kept, at_, low, sign, sign1, less, BitVec.add_right_neg]
  refine ⟨a0, ?_⟩
  rv_block code
  refine ⟨_, .refl, ⟨?_, rfl, rfl, top, ?_⟩, rfl⟩
  · dsimp only; decide
  · simp [saved, put_apply, pushCopy, kept, BitVec.add_comm]

end BtcLean.Impl.ISA.RV64.CoreSpend
