import BtcLean.Impl.ISA.X86.ExecuteMemEqual
import BtcLean.Impl.ISA.X86.ShiftCl

/-!
  # The low bytes of the linked x86-64 comparison

  Checked claims:
  * Shifting a difference by 64 − 8n bits tests equality of the low
    n bytes. The other bytes of both loaded words are unrestricted.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

variable {n : Nat} {a b : Word}


private theorem shiftedZero (x : Word) {k : Nat} (bound : k ≤ 64) :
    x <<< (64 - k) = 0 ↔ x.setWidth k = 0 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have eq := congrArg (fun v : Word => v.getLsbD (64 - k + i)) h
    simpa (disch := omega) only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, decide_eq_true, decide_eq_false,
      Bool.not_false, Bool.true_and,
      Nat.add_sub_cancel_left] using eq
  intro h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases lo : i < 64 - k
  · simp [lo]
  have eq := congrArg (fun v : BitVec k => v.getLsbD (i - (64 - k))) h
  simpa (disch := omega) only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, decide_eq_true, decide_eq_false,
    Bool.not_false, Bool.true_and] using eq

private theorem shiftedSub (x y : Word) {k : Nat} (bound : k ≤ 64) :
    (x - y) <<< (64 - k) = 0 ↔ x.setWidth k = y.setWidth k := by
  have eq := BitVec.setWidth_add (x - y) y bound
  rw [BitVec.sub_add_cancel] at eq
  rw [shiftedZero _ bound, eq]
  constructor
  · intro h
    simp [h]
  intro h
  rw [← BitVec.add_sub_cancel ((x - y).setWidth k) (y.setWidth k), h]
  simp

/-- Two full word reads agree in their low n bytes exactly when
each of the first n memory locations agrees. -/
theorem equalLowBytes (bound : n ≤ 8) :
    (readLE m a 8).setWidth (8 * n) = (readLE m b 8).setWidth (8 * n) ↔
      ∀ j : Nat, j < n → m (a + word j) = m (b + word j) := by
  constructor
  · intro h j hj
    rw [← byteOfWord m a ⟨j, by omega⟩, ← byteOfWord m b ⟨j, by omega⟩]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have eq := congrArg (fun v : BitVec (8 * n) => v.getLsbD (8 * j + i)) h
    simpa (disch := omega) only [BitVec.truncate, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, decide_eq_true, Bool.true_and] using eq
  intro h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq := h (i / 8) (by omega)
  rw [← byteOfWord m a ⟨i / 8, by omega⟩, ← byteOfWord m b ⟨i / 8, by omega⟩] at eq
  have byte := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8)) eq
  simpa (disch := omega) only [BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, decide_eq_true, Bool.true_and, Nat.div_add_mod] using byte

/-- The nonzero short-comparison shift discards all extra
bytes loaded from the two readable eight-byte ranges. -/
theorem shiftedBytes (bound : n < 8) :
    (readLE m b 8 - readLE m a 8) <<< (64 - 8 * n) = 0 ↔
      ∀ j : Nat, j < n → m (a + word j) = m (b + word j) := by
  rw [shiftedSub _ _ (by omega), eq_comm]
  exact equalLowBytes (by omega)

end BtcLean.Impl.ISA.X86.Execute
