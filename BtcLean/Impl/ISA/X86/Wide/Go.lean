import BtcLean.Impl.ISA.X86.Wide.Services
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The stack check of Go functions on the wide x86-64 machine

  At its entry a Go function compares the stack pointer with a bound in the
  goroutine and grows the stack if there is not enough of it. The proofs
  assume enough stack from the start.

  Checked claims:
  * With enough stack, the check at the entry of a function succeeds.
  * A called function has less room. The tactic for the conditions of a call
    knows this.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {m heap : Memory} {r q : Nat → Word} {n k : Nat}

/-- The bound for the stack pointer is at least `n` bytes below it. R14 has the
address of the goroutine. -/
def Room (m : Memory) (r : Nat → Word) (n : Nat) : Prop :=
  (readLE m (r 14 + 16#64) 8).toNat + n ≤ (r 4).toNat

/-- The check of a function with a small frame succeeds. -/
theorem Room.small (h : Room m r n) (some : 0 < n) :
    ¬(r 4).toNat ≤ (readLE m (r 14 + 16#64) 8).toNat := by
  have : _ + n ≤ _ := h
  omega

/-- The check of a function with a large frame succeeds. It compares the bound
with an address `k` bytes below the stack pointer. -/
theorem Room.large (h : Room m r n) {e : Word} (sum : Nat.beq ((e.toNat + k) % 2 ^ 64) 0 = true)
    (less : k < n) : ¬(r 4 + e).toNat ≤ (readLE m (r 14 + 16#64) 8).toNat := by
  have : _ + n ≤ _ := h
  have sum := Nat.eq_of_beq_eq_true sum
  have := (r 4).isLt
  rw [BitVec.toNat_add]
  omega

/-- A called function has less room. -/
theorem Room.call (h : Room m r n) {e : Word} (top : q 4 = r 4 - e) (routine : q 14 = r 14)
    (same : readLE heap (r 14 + 16#64) 8 = readLE m (r 14 + 16#64) 8) {d : Nat}
    (fits : d + e.toNat ≤ n) : Room heap q d := by
  have h : _ + n ≤ _ := h
  have := (r 4).isLt
  rw [Room, routine, same, top, BitVec.toNat_sub]
  omega

/-- The same with an added negative number. -/
theorem Room.deeper (h : Room m r n) {e : Word} (top : q 4 = r 4 + e) (routine : q 14 = r 14)
    (same : readLE heap (r 14 + 16#64) 8 = readLE m (r 14 + 16#64) 8) {d : Nat}
    (fits : d + (-e).toNat ≤ n) : Room heap q d :=
  h.call (top.trans (by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg])) routine same fits

/-- Settle the room of a called function with the room of its caller. -/
macro (name := xRoomTactic) "x_room" : tactic => `(tactic|
  exact Room.deeper (by with_reducible assumption)
    (by
      simp only [↓readPut, readKnown, addLiterals, subLiteral, BitVec.add_assoc]
      rfl)
    (by simp only [↓readPut, readKnown])
    (by first | with_reducible rfl | (simp only [readMemory]; done) | region)
    (by
      simp only [BitVec.reduceNeg, BitVec.reduceToNat, Nat.reduceAdd]
      decide))

macro_rules
  | `(tactic| x_side) => `(tactic| x_room)

end BtcLean.Impl.ISA.X86.Wide
