import BtcLean.Impl.ISA.RV64.Access

/-!
  # Machine code as one numeral

  The code of a hash function has thousands of bytes. The kernel finds an
  instruction much faster in one numeral than in a list of bytes.

  Checked claims:
  * An instruction that is read from the numeral is the instruction that the
    machine fetches from memory with the same bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory State Instruction readLE decode16 decode32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- A linked function. -/
structure CodeNumeral where
  /-- The linked address of the first byte. -/
  base : Nat
  /-- The number of bytes. -/
  size : Nat
  /-- The bytes as a little-endian numeral. -/
  code : Nat

namespace CodeNumeral

/-- The bytes in order of their address. -/
def bytes (c : CodeNumeral) : Array (BitVec 8) :=
  Array.ofFn (n := c.size) fun i => BitVec.ofNat 8 (c.code >>> (8 * i.val))

/-- Decode the instruction at an address. It has to lie inside the function. -/
def fetch (c : CodeNumeral) (pc : Nat) : Option (Instruction × Nat) :=
  match Nat.ble c.base pc with
  | true =>
    let rest := c.code >>> (8 * (pc - c.base))
    match (rest % 4).beq 3 with
    | true => match Nat.ble (pc + 4) (c.base + c.size) with
      | true => (decode32 (rest % 0x100000000)).map (·, 4)
      | false => none
    | false => match Nat.ble (pc + 2) (c.base + c.size) with
      | true => (decode16 (rest % 0x10000)).map (·, 2)
      | false => none
  | false => none

variable {c : CodeNumeral} {m : Memory} {pc n : Nat} {op : Instruction}

private theorem read (mapped : Mapped (BitVec.ofNat 64 c.base) c.bytes m) {off : Nat}
    (bound : off + n ≤ c.size) (small : n ≤ 8) :
    (readLE m (BitVec.ofNat 64 (c.base + off)) n).toNat = c.code >>> (8 * off) % 2 ^ (8 * n) := by
  induction n with
  | zero => simp [readLE, Nat.mod_one]
  | succ n ih =>
    have byte : m (BitVec.ofNat 64 (c.base + off) + BitVec.ofNat 64 n) =
        BitVec.ofNat 8 (c.code >>> (8 * (off + n))) := by
      have at_ := mapped (off + n) (by simp [bytes]; omega)
      rw [← BitVec.ofNat_add] at at_ ⊢
      rw [show c.base + off + n = c.base + (off + n) by omega, at_]
      rw [getElem!_pos _ _ (by simp [bytes]; omega)]
      simp [bytes]
    rw [readLE, byte]
    apply Nat.eq_of_testBit_eq
    intro i
    have low : (readLE m (BitVec.ofNat 64 (c.base + off)) n).getLsbD i =
        (c.code >>> (8 * off) % 2 ^ (8 * n)).testBit i := by
      rw [← ih (by omega) (by omega), BitVec.testBit_toNat]
    rw [BitVec.testBit_toNat, BitVec.getLsbD_or, low, Nat.testBit_mod_two_pow,
      Nat.testBit_mod_two_pow, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight]
    by_cases below : i < 8 * n
    · simp [below, show i < 8 * (n + 1) by omega]
    · by_cases inside : i < 8 * (n + 1)
      · simp [below, inside, show i < 64 by omega, show i - 8 * n < 64 by omega,
          show i - 8 * n < 8 by omega, show 8 * (off + n) + (i - 8 * n) = 8 * off + i by omega]
      · simp [below, inside, show ¬i - 8 * n < 8 by omega]

/-- An instruction of the numeral is the one that the machine fetches. -/
theorem fetch_holds (mapped : Mapped (BitVec.ofNat 64 c.base) c.bytes m)
    (h : c.fetch pc = some (op, n)) (r : Nat → Word) :
    RV64.fetch ⟨BitVec.ofNat 64 pc, r, m⟩ = some (op, n) ∧
      c.base ≤ pc ∧ pc + n ≤ c.base + c.size := by
  unfold fetch at h
  split at h
  · rename_i start
    have start := Nat.ble_eq.mp start
    have at_ : c.base + (pc - c.base) = pc := by omega
    dsimp only at h
    split at h
    · rename_i wide
      split at h
      · rename_i bound
        have bound := Nat.ble_eq.mp bound
        obtain ⟨op', dec, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        refine ⟨?_, start, bound⟩
        have two := read (n := 2) mapped (off := pc - c.base) (by omega) (by decide)
        have four := read (n := 4) mapped (off := pc - c.base) (by omega) (by decide)
        rw [at_] at two four
        have low := Nat.eq_of_beq_eq_true wide
        rw [RV64.fetch]
        dsimp only
        rw [two, four, ite_eq_left (by omega)]
        change (decode32 (c.code >>> (8 * (pc - c.base)) % 0x100000000)).map _ = _
        rw [dec]
        rfl
      · contradiction
    · rename_i narrow
      split at h
      · rename_i bound
        have bound := Nat.ble_eq.mp bound
        obtain ⟨op', dec, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        refine ⟨?_, start, bound⟩
        have two := read (n := 2) mapped (off := pc - c.base) (by omega) (by decide)
        rw [at_] at two
        have low := Nat.ne_of_beq_eq_false narrow
        rw [RV64.fetch]
        dsimp only
        rw [two, ite_eq_right (by omega)]
        change (decode16 (c.code >>> (8 * (pc - c.base)) % 0x10000)).map _ = _
        rw [dec]
        rfl
      · contradiction
  · contradiction

/-- The function is loaded at its address and can run. -/
structure Loaded (c : CodeNumeral) (p : Permissions) (m : Memory) : Prop where
  /-- The memory has the bytes of the function. -/
  mapped : Mapped (BitVec.ofNat 64 c.base) c.bytes m
  /-- The bytes are executable. -/
  executable : Span p.executable (BitVec.ofNat 64 c.base) c.bytes.size

end CodeNumeral

end BtcLean.Impl.ISA.RV64.Reflect
