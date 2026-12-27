import BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral
import BtcLean.Impl.ISA.RV64.WideMachine

/-!
  # The added instructions in a code numeral

  Checked claims:
  * An added instruction that is read from the numeral is the instruction that
    the wide machine fetches from memory with the same bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- Decode an added instruction at an address. It has to lie inside the function. -/
def fetchExtra (c : CodeNumeral) (pc : Nat) : Option (Wide.Extra × Nat) :=
  match Nat.ble c.base pc && Nat.ble (pc + 4) (c.base + c.size) with
  | true =>
    let rest := c.code >>> (8 * (pc - c.base))
    match (rest % 4).beq 3 with
    | true => (Wide.decode32 (rest % 0x100000000)).map (·, 4)
    | false => none
  | false => none

variable {c : CodeNumeral} {m : Memory} {pc n : Nat} {op : Wide.Extra}

/-- An added instruction of the numeral is the one that the machine fetches. -/
theorem fetchExtra_holds (mapped : Mapped (BitVec.ofNat 64 c.base) c.bytes m)
    (h : c.fetchExtra pc = some (op, n)) (r : Nat → Word) :
    Wide.fetch ⟨BitVec.ofNat 64 pc, r, m⟩ = some (op, n) ∧
      c.base ≤ pc ∧ pc + n ≤ c.base + c.size := by
  unfold fetchExtra at h
  split at h
  · rename_i inside
    rw [Bool.and_eq_true] at inside
    have start := Nat.ble_eq.mp inside.1
    have bound := Nat.ble_eq.mp inside.2
    have at_ : c.base + (pc - c.base) = pc := by omega
    dsimp only at h
    split at h
    · rename_i wide
      obtain ⟨op', dec, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      refine ⟨?_, start, bound⟩
      have two := read (n := 2) mapped (off := pc - c.base) (by omega) (by decide)
      have four := read (n := 4) mapped (off := pc - c.base) (by omega) (by decide)
      rw [at_] at two four
      have low := Nat.eq_of_beq_eq_true wide
      rw [Wide.fetch]
      dsimp only
      rw [two, four, ite_eq_left (by omega)]
      change (Wide.decode32 (c.code >>> (8 * (pc - c.base)) % 0x100000000)).map _ = _
      rw [dec]
      rfl
    · contradiction
  · contradiction

end BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral
