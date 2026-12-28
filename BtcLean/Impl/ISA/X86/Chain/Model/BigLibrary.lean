import BtcLean.Impl.ISA.RV64.Chain.Model.BigLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Runtime

/-!
  # A simple library of big integers on x86-64

  Checked claims:
  * `leads_giveNat`: a function that returns a number in a new slice meets a
    contract.
  * `bigLibrary`: the simple library meets all contracts of `math/big`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (access heap Grows next digits digits_le give give_limbs
  value value_eq take_grows)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh Limbs orderWord)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- Return a number in a new slice. -/
def giveNat (v : State → Nat) (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem else if k = 3 ∨ k = 1 then
    BitVec.ofNat 64 (digits (v s)) else s.regs k) (give s.mem (v s))

/-- `nat.setBytes` reads a big-endian number. -/
def setBytes : State → State := giveNat fun s => reversed s.mem (s.regs 7) (s.regs 6).toNat

/-- `nat.lsh` shifts the number at RDI. -/
def lsh : State → State := giveNat fun s =>
  number s.mem (s.regs 7) (8 * (s.regs 6).toNat) * 2 ^ (s.regs 9).toNat

/-- `(*Int).Cmp` compares the integers at RAX and RBX. -/
def cmp (s : State) : State :=
  back s (fun k => if k = 0 then orderWord (value s.mem (s.regs 0)) (value s.mem (s.regs 3))
    else s.regs k) s.mem

variable {serve : Word → State → State} {S : Given} {pc fs : Word} {r : Nat → Word} {f : Flags}
  {m : Memory} {rs l old : List (Word × Nat)} {depth n : Nat} {v : State → Nat}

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
    (eq : v ⟨pc, r, f, m, fs⟩ = w) (small : w < 256 ^ n) {most : Nat} (few : (n + 7) / 8 ≤ most) :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ rs 0x10000 fun q heap => ∃ len cap,
        cap ≤ most ∧ q 3 = BitVec.ofNat 64 len ∧ q 1 = BitVec.ofNat 64 cap ∧
          Fresh (program serve).base m heap old (q 0, 8 * cap) ∧
          Owned (reads access) (writes access) 8 (q 0, 8 * cap) ∧
          Limbs heap (q 0) len cap w) := by
  have words := digits_le small
  have room : 8 * ((8 * digits w + 7) / 8) ≤ heap.room m := by
    have : 0x10000 ≤ heap.room m := ready.room
    omega
  refine leads_back (q := fun k => if k = 0 then next m else if k = 3 ∨ k = 1 then
      BitVec.ofNat 64 (digits w) else r k) (out := give m w) at_ ?_ ready
    ((take_grows room).le (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨digits w, digits w, by omega, rfl, rfl, take_fresh room, take_owned 8 rfl room,
      give_limbs (by omega) (by omega)⟩
  simp only [giveNat, eq]

private theorem shifted_lt {v s k n : Nat} (small : v < 2 ^ (64 * k)) (le : s ≤ 8 * n) :
    v * 2 ^ s < 256 ^ (8 * k + n) := by
  rw [show 256 ^ (8 * k + n) = 2 ^ (64 * k + 8 * n) by
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; congr 1; omega, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le small (Nat.pow_le_pow_right (by decide) le)
    (Nat.two_pow_pos _)

/-- The simple library meets the contracts of `math/big`. -/
theorem bigLibrary (bytes : serve 0x556380#64 = setBytes) (left : serve 0x552500#64 = lsh)
    (order : serve 0x54dcc0#64 = cmp) :
    BigLibrary (program serve) where
  setBytes S r f m fs n ready _ _ _ size small _ := by
    refine leads_giveNat bytes ready (n := n) (by omega) ?_ (reversed_lt m (r 7) n) (by omega)
    dsimp only
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  lsh S r f m fs len cap v ready size _ src size' _ few shift _ limbs := by
    have fit := limbs.fit
    refine leads_giveNat left ready (n := 8 * len + ((r 9).toNat + 7) / 8) (by omega) ?_ ?_
      (by omega)
    · dsimp only
      rw [src, size', size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), limbs.value]
    · exact shifted_lt limbs.lt (by omega)
  cmp S r f m fs d d' len cap len' cap' x y ready _ _ _ _ one two := by
    refine leads_back order rfl ready .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    change orderWord (value m (r 0)) (value m (r 3)) = _
    rw [value_eq one, value_eq two]

end BtcLean.Impl.ISA.X86.Chain.Model
