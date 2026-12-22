import RattleMemoryBytes
import RattleEffects

/-!
  # Contiguous physical storage for user bytes

  To exhibit concrete replies we map each low virtual byte to a physical
  byte at a fixed page offset. The instruction proofs quantify over
  other successful placements too. This witness describes contents at
  the request interface, leaving page tables and cache behavior separate.

  Checked claims:
  * Every virtual memory has matching physical byte contents.
  * Reads at a translated address see the corresponding virtual word.
  * An ordinary physical store preserves the correspondence at every user address.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Every low canonical byte has the same value in both representations. -/
def Backs (bias : Nat) (ram : Contents) (m : Memory) : Prop :=
  ∀ a : Word, a.toNat < 2 ^ 47 → ram.get (bias + a.toNat) = m a

/-- One choice of initial RAM containing all the virtual user bytes. -/
def ramImage (bias : Nat) (m : Memory) : Contents :=
  .ofFn fun x => m (BitVec.ofNat 64 (x - bias))

/-- The physical image agrees with the virtual image throughout user space. -/
theorem ramImage_backs (bias : Nat) (m : Memory) : Backs bias (ramImage bias m) m := by
  intro a _
  simp [ramImage]

variable {bias : Nat} {ram : Contents} {m : Memory} {a : Word} {n : Nat}
  {permit : Word → Prop}

private theorem within (span : UserSpan permit a n) {i : Nat} (hi : i < n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  have bound := span.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

/-- Every permitted contiguous access has the same bytes after translation. -/
theorem Backs.bytes (h : Backs bias ram m) (span : UserSpan permit a n) :
    BytesAt ram m a (bias + a.toNat) n := by
  intro i hi
  have hit := h _ (span.2 i hi).1
  rwa [within span hi, ← Nat.add_assoc] at hit

private theorem unwritten {p j : Nat} (f : Nat → Byte)
    (outside : ∀ i, i < n → p + i ≠ j) :
    (ram.write ((List.range n).map fun i => (p + i, f i))).get j = ram.get j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, Contents.write, List.foldl_append]
    change ((ram.write _).set (p + n) (f n)).get j = _
    rw [Table.get_set, ite_eq_right (by simpa using Ne.symm (outside n (by omega)))]
    exact ih (fun i hi => outside i (by omega))

/-- The physical write updates every covered byte and leaves every
uncovered byte alone, maintaining agreement with the virtual store. -/
theorem Backs.store (h : Backs bias ram m) (v : Word) (span : UserSpan permit a n)
    (bound : n ≤ 8) :
    Backs bias (ram.write (Loc.place (List.range' (bias + a.toNat) n) v)) (storeLE n m a v) := by
  intro x user
  by_cases inside : (x - a).toNat < n
  · have hit := store_agrees ram m a v (bias + a.toNat) n bound _ inside
    rw [Nat.add_assoc, ← within span inside, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.add_comm a, BitVec.sub_add_cancel] at hit
    exact hit
  · rw [store_bytes m a v _ _ bound, show storeLE n m a v x = m x from ite_eq_right inside]
    apply Eq.trans _ (h x user)
    apply unwritten
    intro i hi same
    have eq : a + BitVec.ofNat 64 i = x := by
      apply BitVec.eq_of_toNat_eq
      rw [within span hi]
      omega
    apply inside
    rw [← eq, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact hi

#assert_axioms ramImage_backs
#assert_axioms Backs.bytes
#assert_axioms Backs.store

end BtcLean.Impl.ISA.X86.Rattle
