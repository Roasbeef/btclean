import BtcLean.Impl.ISA.BlockRules.Forest
import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.Symbolic.Regions

/-!
  # The merkle store of btcd in memory

  The structure blockchain.rollingMerkleTreeStore has 32 bytes: the slice of the
  roots and the number of leaves. The last root of the slice belongs to the
  smallest tree. The lists here start with it.

  Checked claims:
  * `Roots.same`: unchanged ranges keep the roots.
  * `slot_part`, `slot_apart`: the places of the roots do not overlap.
  * `slot_shift`, `slot_word`: the code finds the places.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The roots lie behind each other from `d` on. The first one of the list is the
last one in memory. -/
def Roots (m : Memory) (d : Word) : List Hash256 → Prop
  | [] => True
  | h :: rest => Symbolic.Bytes m (d + BitVec.ofNat 64 (32 * rest.length)) h.bytes ∧ Roots m d rest

/-- The store at `s` has these roots and `n` leaves. The array at `d` has room
for `cap` roots. -/
structure StoreAt (m : Memory) (s d : Word) (cap n : Nat) (roots : List Hash256) : Prop where
  /-- The array of the roots. -/
  data : readLE m s 8 = d
  /-- The number of roots. -/
  len : readLE m (s + 8#64) 8 = BitVec.ofNat 64 roots.length
  /-- The room of the array. -/
  cap : readLE m (s + 16#64) 8 = BitVec.ofNat 64 cap
  /-- The number of leaves. -/
  leaves : readLE m (s + 24#64) 8 = BitVec.ofNat 64 n
  /-- The roots. -/
  roots : Roots m d roots

variable {m heap : Memory} {d : Word} {i j n cap : Nat} {roots : List Hash256}

/-- The place of one root. -/
theorem slot_part (lt : i < cap) (small : 32 * cap ≤ 2 ^ 64) :
    Part (d + BitVec.ofNat 64 (32 * i), 32) (d, 32 * cap) :=
  Part.at_ (s := (d, 32 * cap)) _ _ (by rw [BitVec.toNat_ofNat]; dsimp only; omega)

/-- The places below a root do not meet it. -/
theorem slot_apart (small : 32 * i + 32 ≤ 2 ^ 64) :
    Apart (d + BitVec.ofNat 64 (32 * i), 32) (d, 32 * i) := by
  intro x one two
  have one : (x - (d + BitVec.ofNat 64 (32 * i))).toNat < 32 := one
  have two : (x - d).toNat < 32 * i := two
  have := d.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at one two
  omega

/-- The code computes the address of a place. -/
theorem slot_shift (d : Word) (i : Nat) :
    BitVec.ofNat 64 i <<< 5 + d = d + BitVec.ofNat 64 (32 * i) := by
  have two : BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [two, BitVec.add_comm]

/-- One less than a length. -/
theorem length_pred (i : Nat) :
    BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 = BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show 1#64 + 18446744073709551615#64 = 0#64 from rfl,
    BitVec.add_zero]

/-- The code computes the address of the last place from the length. -/
theorem slot_word (d : Word) (i : Nat) :
    (BitVec.ofNat 64 (i + 1) + 18446744073709551615#64) <<< 5 + d =
      d + BitVec.ofNat 64 (32 * i) := by
  rw [length_pred, slot_shift]

/-- A place can be used like the array. -/
theorem slot_owned {read write : Word → Prop} (own : Owned read write 8 (d, 32 * cap))
    (lt : i < cap) : Owned read write 8 (d + BitVec.ofNat 64 (32 * i), 32) := by
  have fits := own.write.1
  have aligned := own.aligned
  refine ⟨⟨?_, own.read.field _ _ (by omega)⟩, own.write.field _ _ (by omega)⟩
  dsimp only at aligned fits ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Unchanged ranges keep the roots. -/
theorem Roots.same (h : Roots m d roots) (size : 32 * roots.length ≤ n) (small : n ≤ 2 ^ 64)
    (same : Same (d, n) m heap) : Roots heap d roots := by
  induction roots with
  | nil => trivial
  | cons r rest ih =>
    rw [List.length_cons] at size
    refine ⟨h.1.same r.length_val fun x hit => same x ?_, ih h.2 (by omega)⟩
    have hit : (x - (d + BitVec.ofNat 64 (32 * rest.length))).toNat < 32 := hit
    change (x - d).toNat < n
    have := d.isLt
    have := x.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hit ⊢
    omega

/-- A copy has the same roots. -/
theorem Roots.copy {b : Word} (h : Roots m d roots) (size : 32 * roots.length ≤ n)
    (copy : Copy m heap b d n) : Roots heap b roots := by
  induction roots with
  | nil => trivial
  | cons r rest ih =>
    rw [List.length_cons] at size
    refine ⟨fun i lt => ?_, ih h.2 (by omega)⟩
    have : r.bytes.length = 32 := r.length_val
    have := copy (32 * rest.length + i) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, ← h.1 i lt, BitVec.add_assoc,
      ← BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Chain
