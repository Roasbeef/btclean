import BtcLean.Impl.ISA.RV64.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Digits

/-!
  # A simple library of big integers

  Checked claims:
  * `bigLibrary`: the simple library meets all contracts of `math/big`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- Return a number in a new slice. -/
def giveNat (v : State → Nat) (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else if k = 11 ∨ k = 12 then
    BitVec.ofNat 64 (digits (v s)) else s.regs k, give s.mem (v s)⟩

/-- `nat.setBytes` reads a big-endian number. -/
def setBytes : State → State := giveNat fun s => reversed s.mem (s.regs 13) (s.regs 14).toNat

/-- `nat.lsh` shifts the number at X13. -/
def lsh : State → State := giveNat fun s =>
  number s.mem (s.regs 13) (8 * (s.regs 14).toNat) * 2 ^ (s.regs 16).toNat

variable {serve : Word → State → State} {S : Given} {pc : Word} {r : Nat → Word} {m : Memory}
  {rs l old : List (Word × Nat)} {depth n : Nat} {v : State → Nat}

private theorem reversed_lt (m : Memory) (a : Word) (n : Nat) : reversed m a n < 256 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [reversed, pow_succ]
    have := (m (a + BitVec.ofNat 64 n)).isLt
    omega

/-- A function that returns a number of at most `n` bytes meets a contract
with the usual cost. -/
theorem leads_giveNat (at_ : serve pc = giveNat v)
    (ready : Ready (program serve) S r m rs l depth 0x10000) (le : n ≤ 0xf000) {w : Nat}
    (eq : v ⟨pc, r, m⟩ = w) (small : w < 256 ^ n) :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩
      (Returned (program serve) ⟨pc, r, m⟩ rs 0x10000 fun q heap => ∃ len cap,
        q 11 = BitVec.ofNat 64 len ∧ q 12 = BitVec.ofNat 64 cap ∧
          Fresh (program serve) m heap old (q 10, 8 * cap) ∧
          Owned access.readable access.writable 8 (q 10, 8 * cap) ∧
          Limbs heap (q 10) len cap w) := by
  have words := digits_le small
  have room : 8 * ((8 * digits w + 7) / 8) ≤ heap.room m := by
    have : 0x10000 ≤ heap.room m := ready.room
    omega
  have grows : Grows (r 2) rs 0x10000 m (give m w) := (take_grows room).le (by omega)
  refine leads_serve at_ ?_ ?_
  · simp only [giveNat, eq]
    exact grows.frozen
  · simp only [giveNat, eq]
    exact grows.returned rfl rfl ⟨digits w, digits w, rfl, rfl, take_fresh room,
      take_owned 8 rfl room, give_limbs (by omega) (by omega)⟩

private theorem pow_le_bytes {s n : Nat} (le : s ≤ 8 * n) : 2 ^ s ≤ 256 ^ n := by
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) le

/-- The simple library meets the contracts of `math/big`. -/
theorem bigLibrary (bytes : serve 0x11bf30#64 = setBytes) (left : serve 0x119ce8#64 = lsh) :
    BigLibrary (program serve) where
  setBytes S r m n ready _ _ _ size small _ := by
    refine leads_giveNat bytes ready (n := n) (by omega) ?_ (reversed_lt m (r 13) n)
    dsimp only
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  lsh S r m len cap v ready size _ src size' _ few shift _ limbs := by
    have fit := limbs.fit
    refine leads_giveNat left ready (n := 8 * len + 512) (by omega) ?_ ?_
    · dsimp only
      rw [src, size', size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), limbs.value]
    · have := limbs.lt
      rw [Nat.pow_add, show 256 ^ (8 * len) = 2 ^ (64 * len) by
        rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; congr 1; omega]
      exact Nat.mul_lt_mul_of_lt_of_le this (pow_le_bytes shift)
        (Nat.pow_pos (by decide))

end BtcLean.Impl.ISA.RV64.Chain.Model
