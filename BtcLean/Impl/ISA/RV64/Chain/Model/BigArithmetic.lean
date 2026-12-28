import BtcLean.Impl.ISA.RV64.Chain.Go.BigArithmetic
import BtcLean.Impl.ISA.RV64.Chain.Model.BigLibrary

/-!
  # A simple library for the arithmetic of big integers

  Checked claims:
  * `bigArithmetic`: the simple library meets all contracts for the arithmetic
    of the difficulty.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The memory after a function has set the integer at `a` to `z`. -/
def putBig (m : Memory) (a : Word) (z : Int) : Memory :=
  let n := BitVec.ofNat 64 (digits z.natAbs)
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 1 (give m z.natAbs) a (if z < 0 then 1#64 else 0#64))
    (a + 8#64) (next m)) (a + 16#64) n) (a + 24#64) n

/-- A function that sets the integer at X10. -/
def setBig (z : State → Int) (s : State) : State :=
  ⟨s.regs 1, s.regs, putBig s.mem (s.regs 10) (z s)⟩

/-- `(*Int).Bytes` returns the number of bytes in X11. -/
def bytes (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 11 then
    BitVec.ofNat 64 ((Nat.size (value s.mem (s.regs 10)).natAbs + 7) / 8) else s.regs k, s.mem⟩

/-- `(*Int).Rsh` shifts the integer at X11. -/
def rsh : State → State := setBig fun s => value s.mem (s.regs 11) / 2 ^ (s.regs 12).toNat

/-- `(*Int).Add` adds the integers at X11 and X12. -/
def add : State → State := setBig fun s => value s.mem (s.regs 11) + value s.mem (s.regs 12)

/-- `(*Int).Div` divides the integer at X11 by the integer at X12. -/
def div : State → State := setBig fun s => value s.mem (s.regs 11) / value s.mem (s.regs 12)

/-- `(*Int).mul` multiplies the integers at X12 and X13. -/
def mul : State → State := setBig fun s => value s.mem (s.regs 12) * value s.mem (s.regs 13)

variable {serve : Word → State → State} {S : Given} {pc : Word} {r : Nat → Word} {m : Memory}
  {rs l old : List (Word × Nat)} {depth n most : Nat} {v : State → Int} {z : Int}

/-- A function that sets an integer of at most `n` bytes meets a contract with
the usual cost. -/
theorem leads_setBig (at_ : serve pc = setBig v)
    (ready : Ready (program serve) S r m rs l depth 0x10000) (mem : (r 10, 32) ∈ rs)
    (le : n ≤ 0xf000) (eq : v ⟨pc, r, m⟩ = z) (small : z.natAbs < 256 ^ n)
    (few : (n + 7) / 8 ≤ most) :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩
      (Returned (program serve) ⟨pc, r, m⟩ rs 0x10000 fun q heap => q 10 = r 10 ∧
        SetBig (program serve) m heap old (r 10) most z) := by
  have words := digits_le small
  have room : 8 * ((8 * digits z.natAbs + 7) / 8) ≤ heap.room m := by
    have : 0x10000 ≤ heap.room m := ready.room
    omega
  have writes : Changes [(r 10, 32)] (give m z.natAbs) (putBig m (r 10) z) := by
    refine changes_store (changes_store (changes_store (changes_store .refl ?_ (.head _) _)
      ?_ (.head _) _) ?_ (.head _) _) ?_ (.head _) _
    all_goals region
  have able : ∀ s ∈ [(r 10, 32)], ∀ x, Hits s x → access.writable x ∧ ¬heap.records x := by
    intro s one x hit
    obtain rfl := List.mem_singleton.mp one
    exact ⟨(ready.able _ mem x hit).1, (ready.able _ mem x hit).2.1⟩
  have grows : Grows (r 2) rs 0x10000 m (putBig m (r 10) z) :=
    ((take_grows room).trans (.writes writes able fun s one x hit _ off => by
      obtain rfl := List.mem_singleton.mp one
      exact outside_iff.mp off _ mem hit)).le (by omega)
  have new := take_fresh (serve := serve) (f := fun i => BitVec.ofNat 8 (z.natAbs / 256 ^ i))
    (old := []) room
  have fresh : Fresh (program serve) m (putBig m (r 10) z) old
      (next m, 8 * digits z.natAbs) := fun x hit => by
    have := new x hit
    refine ⟨this.1, this.2.1, ?_, fun live => ?_⟩
    · change heap.live _ x
      rw [(view_changes writes fun s one x hit => (able s one x hit).2).1]
      exact this.2.2.1
    · obtain ⟨_, none, _⟩ := this.2.2.2 live
      cases none
  have kept : Same (next m, 8 * digits z.natAbs) (give m z.natAbs) (putBig m (r 10) z) := by
    intro x hit
    refine writes x (outside_iff.mpr fun s one other => ?_)
    obtain rfl := List.mem_singleton.mp one
    obtain ⟨_, none, _⟩ := (new x hit).2.2.2 (ready.held _ mem x other).live
    cases none
  refine leads_serve at_ ?_ ?_
  · simp only [setBig, eq]
    exact grows.frozen
  · simp only [setBig, eq]
    refine grows.returned rfl rfl ⟨rfl, next m, digits z.natAbs, _, by omega,
      fresh, take_owned 8 rfl room, ?_⟩
    constructor
    · rw [putBig, read_miss (by region), read_miss (by region), read_miss (by region), read_one]
      split <;> rfl
    · rw [putBig, read_miss (by region), read_miss (by region), read_eight]
    · rw [putBig, read_miss (by region), read_eight]
    · rw [putBig, read_eight]
    · exact (give_limbs (by omega) (by omega)).same kept

private theorem small {a d : Word} {len cap k : Nat} (big : Big m a d len cap z)
    (le : k ≤ z.natAbs) : k < 256 ^ (8 * len) := by
  refine lt_of_le_of_lt le (lt_of_lt_of_eq big.limbs.lt ?_)
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
  congr 1
  omega

private theorem sum_small {a a' d d' : Word} {len cap len' cap' : Nat} {x y : Int}
    (big : Big m a d len cap x) (big' : Big m a' d' len' cap' y) :
    (x + y).natAbs < 256 ^ (8 * max len len' + 1) := by
  have one := lt_of_lt_of_le (small big le_rfl)
    (Nat.pow_le_pow_right (n := 256) (j := 8 * max len len') (show 0 < 256 by decide) (by omega))
  have two := lt_of_lt_of_le (small big' le_rfl)
    (Nat.pow_le_pow_right (n := 256) (j := 8 * max len len') (show 0 < 256 by decide) (by omega))
  rw [pow_succ]
  omega

/-- The simple library meets the contracts for the arithmetic. -/
theorem bigArithmetic (one : serve 0x116458#64 = bytes) (two : serve 0x117768#64 = rsh)
    (three : serve 0x1159e8#64 = add) (four : serve 0x115f08#64 = div)
    (five : serve 0x115d08#64 = mul) : BigArithmetic (program serve) where
  bytes S r m d len cap x ready _ _ big _ := by
    refine leads_serve one .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl ?_)
    change BitVec.ofNat 64 ((Nat.size (value m (r 10)).natAbs + 7) / 8) = _
    rw [value_eq big]
  rsh S r m d len cap x ready same _ _ big pos few := by
    have fit := big.limbs.fit
    refine leads_setBig two ready (.tail _ (.head _)) (n := 8 * len) (by omega) (by
      dsimp only
      rw [same, value_eq big]) (small big ?_) (by omega)
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le pos
    exact Nat.div_le_self a _
  add S r m d d' len cap len' cap' x y ready _ _ _ _ big pos few _ _ big' pos' few' := by
    have fit := big.limbs.fit
    have fit' := big'.limbs.fit
    refine leads_setBig three ready (.tail _ (.head _)) (n := 8 * max len len' + 1) (by omega) (by
      dsimp only
      rw [value_eq big, value_eq big']) (sum_small big big') (by omega)
  addSelf S r m d d' len cap len' cap' x y ready same _ _ big' _ few' _ _ big _ few := by
    have fit := big.limbs.fit
    have fit' := big'.limbs.fit
    exact leads_setBig three ready (.tail _ (.head _)) (n := 8 * max len len' + 1) (by omega) (by
      dsimp only
      rw [same, value_eq big, value_eq big']) (sum_small big big') (by omega)
  div S r m d d' len cap len' cap' x y ready _ _ _ _ big pos few _ _ big' pos' few' := by
    have fit := big.limbs.fit
    refine leads_setBig four ready (.tail _ (.head _)) (n := 8 * len) (by omega) (by
      dsimp only
      rw [value_eq big, value_eq big']) (small big ?_) (by omega)
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le pos
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le pos'.le
    exact Nat.div_le_self a b
  divSelf S r m d d' len cap len' cap' x y ready same _ _ big pos few _ _ big' pos' few' := by
    have fit := big.limbs.fit
    refine leads_setBig four ready (.tail _ (.head _)) (n := 8 * len) (by omega) (by
      dsimp only
      rw [same, value_eq big, value_eq big']) (small big ?_) (by omega)
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le pos
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le pos'.le
    exact Nat.div_le_self a b
  mul S r m d d' len cap len' cap' x y ready _ _ _ _ _ big few _ _ big' few' := by
    have fit := big.limbs.fit
    have fit' := big'.limbs.fit
    refine Leads.mono (leads_setBig (most := len + len' + 5) (old := []) five
      ready (.tail _ (.head _)) (n := 8 * len + 8 * len') (by omega) (by
      dsimp only
      rw [value_eq big, value_eq big']) ?_ (by omega)) fun t done =>
        { done with out := done.out.2 }
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul'' (small big le_rfl) (small big' le_rfl)

end BtcLean.Impl.ISA.RV64.Chain.Model
