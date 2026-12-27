import BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral
import BtcLean.Impl.ISA.Reflect.Force
import BtcLean.Impl.ISA.X86.Wide.Stretch

/-!
  # x86-64 instructions in a code numeral

  Checked claims:
  * An instruction that is read from the numeral is the instruction that the
    machine fetches from memory with the same bytes.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)

/-- The low `k` bytes of a numeral. -/
def window : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | k + 1, n => BitVec.ofNat 8 n :: window k (n >>> 8)

/-- Decode the instruction at an address. It has to lie inside the function. -/
def fetch (c : CodeNumeral) (pc : Nat) : Option (Wide.Instruction × Nat) :=
  match Nat.ble c.base pc && Nat.ble pc (c.base + c.size) with
  | true => forceNat (c.code >>> (8 * (pc - c.base)) % 2 ^ 120) fun w =>
    Wide.front (window (min 15 (c.base + c.size - pc)) w)
  | false => none

variable {c : CodeNumeral} {m : Memory} {pc n k : Nat} {op : Wide.Instruction}

private theorem window_length : ∀ k n, (window k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg (· + 1) (window_length k (n >>> 8))

private theorem window_get : ∀ (k n i : Nat) (h : i < (window k n).length),
    (window k n)[i] = BitVec.ofNat 8 (n >>> (8 * i))
  | 0, _, _, h => absurd h (by simp [window])
  | k + 1, n, 0, _ => rfl
  | k + 1, n, i + 1, h => by
    change (window k (n >>> 8))[i]'(by simpa [window] using h) = _
    rw [window_get k (n >>> 8) i, ← Nat.shiftRight_add]
    congr 2
    omega

/-- An instruction of the numeral is the one that the machine fetches. -/
theorem fetch_holds (mapped : Mapped (BitVec.ofNat 64 c.base) c.bytes m)
    (h : fetch c pc = some (op, n)) :
    Wide.decode (parcels m (BitVec.ofNat 64 pc) n) = some (op, []) ∧ 0 < n ∧ n ≤ 15 ∧
      c.base ≤ pc ∧ pc + n ≤ c.base + c.size := by
  unfold fetch at h
  split at h
  · rename_i inside
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at inside
    rw [forceNat_eq] at h
    obtain ⟨dec, pos, short, size⟩ := Wide.front_spec h
    rw [window_length] at size
    refine ⟨?_, pos, short, inside.1, by omega⟩
    have same : parcels m (BitVec.ofNat 64 pc) n =
        (window (min 15 (c.base + c.size - pc))
          (c.code >>> (8 * (pc - c.base)) % 2 ^ 120)).take n := by
      apply List.ext_getElem
      · rw [List.length_take, window_length]
        simp only [parcels, List.length_ofFn]
        omega
      · intro i lt _
        have lt : i < n := by simpa [parcels] using lt
        rw [List.getElem_take, window_get]
        simp only [parcels, List.getElem_ofFn]
        have at_ := mapped (pc - c.base + i) (by simp [CodeNumeral.bytes]; omega)
        rw [← BitVec.ofNat_add, show c.base + (pc - c.base + i) = pc + i by omega,
          getElem!_pos _ _ (by simp [CodeNumeral.bytes]; omega)] at at_
        rw [← BitVec.ofNat_add, at_]
        simp only [CodeNumeral.bytes, Array.getElem_ofFn]
        apply BitVec.eq_of_getLsbD_eq
        intro j small
        simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
        have low : 8 * i + j < 120 := by omega
        simp [small, low, show 8 * (pc - c.base + i) + j = 8 * (pc - c.base) + (8 * i + j) by omega]
    rw [same]
    exact dec
  · contradiction

end BtcLean.Impl.ISA.X86.Reflect
