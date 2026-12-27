import BtcLean.Impl.ISA.RV64.Chain.Model.Grows

/-!
  # Allocation in the simple heap

  Checked claims:
  * `take_grows`: an allocation is a step of the library. It costs its size,
    rounded up to words.
  * `take_fresh`, `take_owned` and `take_byte`: the object is new, and it has
    the stated contents.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The first free word of the heap. -/
def next (m : Memory) : Word := BitVec.ofNat 64 (0x10000100 + 8 * used m)

/-- Allocate `n` bytes with the contents `f`. -/
def take (m : Memory) (n : Nat) (f : Nat → BitVec 8) : Memory := fun x =>
  if (x - next m).toNat < n then f (x - next m).toNat
  else storeLE 8 m counter (BitVec.ofNat 64 (used m + (n + 7) / 8)) x

variable {serve : Word → State → State} {sp : Word} {rs : List (Word × Nat)} {n : Nat}
  {m : Memory} {x : Word} {f : Nat → BitVec 8}

/-- The words in use fit in the heap. -/
theorem used_le (m : Memory) : used m ≤ 0x1000000 := min_le_left _ _

private theorem next_nat (m : Memory) : (next m).toNat = 0x10000100 + 8 * used m := by
  have := used_le m
  rw [next, BitVec.toNat_ofNat]
  omega

/-- The addresses of the new object. -/
theorem next_hits (hit : Hits (next m, n) x) (room : 8 * ((n + 7) / 8) ≤ heap.room m) :
    0x10000100 + 8 * used m ≤ x.toNat ∧ x.toNat < 0x10000100 + 8 * used m + n := by
  have hit : (x - next m).toNat < n := hit
  have := x.isLt
  have := used_le m
  have room : 8 * ((n + 7) / 8) ≤ 8 * (0x1000000 - used m) := room
  rw [BitVec.toNat_sub, next_nat] at hit
  omega

private theorem take_off (off : ¬Hits (next m, n) x) (plain : ¬heap.records x) :
    take m n f x = m x := by
  have off : ¬(x - next m).toNat < n := off
  have plain : ¬(x - counter).toNat < 8 := plain
  rw [take, ite_eq_right off, storeLE, ite_eq_right plain]

private theorem take_used (room : 8 * ((n + 7) / 8) ≤ heap.room m) :
    used (take m n f) = used m + (n + 7) / 8 := by
  have room' : 8 * ((n + 7) / 8) ≤ 8 * (0x1000000 - used m) := room
  have := used_le m
  have same : readLE (take m n f) counter 8 =
      readLE (storeLE 8 m counter (BitVec.ofNat 64 (used m + (n + 7) / 8))) counter 8 :=
    read_agree fun x hit => ite_eq_right fun near => by
      have := next_hits near room
      have hit : (x - counter).toNat < 8 := hit
      bv_omega
  rw [used, same, read_eight, BitVec.toNat_ofNat]
  omega

/-- An allocation is a step of the library. -/
theorem take_grows (room : 8 * ((n + 7) / 8) ≤ heap.room m) :
    Grows sp rs (8 * ((n + 7) / 8)) m (take m n f) := by
  have now := take_used (f := f) room
  have room' : 8 * ((n + 7) / 8) ≤ 8 * (0x1000000 - used m) := room
  have := used_le m
  refine ⟨fun x fixed => ?_, fun x live => ⟨?_, live.2⟩, ?_, fun x safe _ => ?_⟩
  · have fixed : ¬0x10000000 ≤ x.toNat := fixed
    refine take_off (fun hit => ?_) fun mine => ?_
    · have := next_hits hit room
      omega
    · have mine : (x - counter).toNat < 8 := mine
      bv_omega
  · rw [now]
    have := live.1
    omega
  · change 8 * (0x1000000 - used m) ≤ 8 * (0x1000000 - used _) + _
    rw [now]
    omega
  · refine take_off (fun hit => ?_) safe.user
    have := next_hits hit room
    have := safe.live.1
    omega

/-- The object is new. -/
theorem take_fresh (room : 8 * ((n + 7) / 8) ≤ heap.room m) {old : List (Word × Nat)} :
    Fresh (program serve) m (take m n f) old (next m, n) := fun x hit => by
  have at_ := next_hits hit room
  have room' : 8 * ((n + 7) / 8) ≤ 8 * (0x1000000 - used m) := room
  have := used_le m
  refine ⟨?_, fun mine => ?_, ⟨?_, fun other => ?_⟩, fun live => ?_⟩
  · change 0x10000000 ≤ x.toNat
    omega
  · have mine : (x - counter).toNat < 8 := mine
    bv_omega
  · rw [take_used room]
    omega
  · have other : (x - buffer).toNat < 64 := other
    bv_omega
  · have := live.1
    omega

/-- The program may read and write it. -/
theorem take_owned (al : Nat) (dvd : 8 % al = 0) (room : 8 * ((n + 7) / 8) ≤ heap.room m) :
    Owned access.readable access.writable al (next m, n) := by
  have room' : 8 * ((n + 7) / 8) ≤ 8 * (0x1000000 - used m) := room
  have := used_le m
  have at_ := next_nat m
  have fits : (next m).toNat + n ≤ 2 ^ 64 := by omega
  refine ⟨⟨?_, fits, fun _ _ => trivial⟩, fits, fun i lt => ?_⟩
  · dsimp only
    rw [at_]
    refine Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero dvd).trans ?_)
    omega
  · change 0x10000000 ≤ (next m + BitVec.ofNat 64 i).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, at_]
    omega

/-- The bytes of the object. -/
theorem take_byte (room : 8 * ((n + 7) / 8) ≤ heap.room m) {i : Nat} (lt : i < n) :
    take m n f (next m + BitVec.ofNat 64 i) = f i := by
  have room' : 8 * ((n + 7) / 8) ≤ 8 * (0x1000000 - used m) := room
  have eq : (next m + BitVec.ofNat 64 i - next m).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  rw [take, eq, ite_eq_left lt]

end BtcLean.Impl.ISA.RV64.Chain.Model
