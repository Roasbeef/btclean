import BtcLean.Impl.ISA.Core.LegacyChecker
import BtcLean.Impl.ISA.Core.ScriptRange
import BtcLean.Impl.ISA.Spend.TxStorage

/-!
  # Separate external storage for every Core script

  Each script uses external storage in a caller-owned byte pool.
  Even empty scripts occupy distinct, 16-byte aligned slices.
  These are readable ranges with no claim about allocator provenance.

  Checked claims:
  * Unused capacity is at most 32 bytes per script.
  * Each pointer names the exact original script in its reserved range.
  * Every slice is aligned and disjoint from each earlier slice.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

open Spend.TxFixture (pool poolAt scriptPtr)

/-- Reserve a whole number of 16-byte units above the inline threshold. -/
def reserve (n : Nat) : Nat := max 32 ((n + 15) / 16 * 16)

/-- Every reservation holds its script, exceeds 28 bytes, adds at
most 32 spare bytes and ends at a multiple of 16. -/
theorem reserve_spec (n : Nat) :
    n ≤ reserve n ∧ 28 < reserve n ∧ reserve n ≤ n + 32 ∧ reserve n % 16 = 0 := by
  unfold reserve
  omega

/-- Give each script a separate slice larger than the inline case. -/
def buffers (xs : List (List UInt8)) : List (List UInt8) :=
  xs.map fun bytes => bytes ++ List.replicate (reserve bytes.length - bytes.length) 0

/-- The script pointers advance over both data and unused capacity. -/
def dataAt (base : Word) (xs : List (List UInt8)) (i : Nat) : Word :=
  scriptPtr base (buffers xs) i

private theorem sliceSize (b : List UInt8) :
    (b ++ List.replicate (reserve b.length - b.length) (0 : UInt8)).length =
      reserve b.length := by
  rw [List.length_append, List.length_replicate, Nat.add_sub_of_le (reserve_spec _).1]

/-- The combined buffer adds at most 32 bytes per script. -/
theorem buffers_length (xs : List (List UInt8)) :
    (buffers xs).flatten.length ≤ xs.flatten.length + 32 * xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons b rest ih =>
    change ((b ++ List.replicate (reserve b.length - b.length) 0) ++
      (buffers rest).flatten).length ≤ (b ++ rest.flatten).length + 32 * (rest.length + 1)
    rw [List.length_append, sliceSize, List.length_append]
    have := reserve_spec b.length
    omega

private theorem multiple (xs : List (List UInt8)) : (buffers xs).flatten.length % 16 = 0 := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    change ((b ++ List.replicate (reserve b.length - b.length) 0) ++
      (buffers rest).flatten).length % 16 = 0
    rw [List.length_append, sliceSize, Nat.add_mod, ih, (reserve_spec _).2.2.2]

variable {base : Word} {xs : List (List UInt8)} {i j : Nat}

private theorem afterOne (hi : i < xs.length) :
    ((buffers xs).take (i + 1)).flatten.length =
      ((buffers xs).take i).flatten.length + reserve xs[i].length := by
  rw [List.take_succ_eq_append_getElem (by simpa [buffers] using hi),
    List.flatten_append, List.length_append]
  simp only [buffers, List.getElem_map, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [sliceSize]

private theorem monotone (a b : Nat) (h : a ≤ b) (ys : List (List UInt8)) :
    (ys.take a).flatten.length ≤ (ys.take b).flatten.length := by
  have initial : ys.take a <+: ys.take b := List.take_prefix_take_left h
  obtain ⟨rest, eq⟩ := initial
  rw [← eq, List.flatten_append, List.length_append]
  omega

private theorem offsetLe (hi : i < xs.length) :
    ((buffers xs).take i).flatten.length + reserve xs[i].length ≤
      (buffers xs).flatten.length := by
  rw [← afterOne hi]
  have all := monotone (i + 1) (buffers xs).length (by simpa [buffers] using hi) (buffers xs)
  simpa using all

private theorem position (hi : i < xs.length)
    (room : base.toNat + (buffers xs).flatten.length ≤ 2 ^ 64) :
    (dataAt base xs i).toNat = base.toNat + ((buffers xs).take i).flatten.length := by
  have h := offsetLe hi
  have := reserve_spec xs[i].length
  rw [dataAt, scriptPtr, word, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- An aligned pool gives every script, including empty ones, a
16-byte aligned start. -/
theorem aligned (hi : i < xs.length)
    (room : base.toNat + (buffers xs).flatten.length ≤ 2 ^ 64)
    (start : base.toNat % 16 = 0) : (dataAt base xs i).toNat % 16 = 0 := by
  have split : (buffers xs).take i = buffers (xs.take i) := by simp [buffers]
  rw [position hi room, Nat.add_mod, start, split, multiple]

/-- The later pointer follows the entire earlier reserved slice, even
when the two original scripts are both empty. -/
theorem separated (hi : i < xs.length) (hj : j < xs.length) (lt : i < j)
    (room : base.toNat + (buffers xs).flatten.length ≤ 2 ^ 64) :
    (dataAt base xs i).toNat + reserve xs[i].length ≤ (dataAt base xs j).toNat := by
  rw [position hi room, position hj room, Nat.add_assoc, ← afterOne hi]
  exact Nat.add_le_add_left (monotone _ _ lt _) _

/-- A script fits its reserved slice and every byte reads back at
its original index. -/
theorem dataRange {m : Memory} {ls : List Segment} (image : Installed m ls)
    (member : pool base (buffers xs) ∈ ls)
    (room : base.toNat + (buffers xs).flatten.length < 2 ^ 64)
    (bound : xs.flatten.length ≤ 2 ^ 20) (hi : i < xs.length) :
    let p := dataAt base xs i
    p.toNat + reserve xs[i].length ≤ base.toNat + (buffers xs).flatten.length ∧
      ScriptRange m p (p + word xs[i].length) xs[i] := by
  have len := offsetLe hi
  have reserveBound := reserve_spec xs[i].length
  have cap : (dataAt base xs i).toNat + reserve xs[i].length ≤
      base.toNat + (buffers xs).flatten.length := by rw [position hi room.le]; omega
  have size : xs[i].length ≤ xs.flatten.length := by
    have decomp := congrArg List.flatten (List.take_append_drop i xs)
    rw [List.flatten_append, List.drop_eq_getElem_cons hi, List.flatten_cons] at decomp
    rw [← decomp, List.length_append, List.length_append]
    omega
  refine ⟨cap, ?_, by omega, ?_⟩
  · rw [word, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  intro k hk
  have index : i < (buffers xs).length := by simpa [buffers] using hi
  have inside : k < (buffers xs)[i].length := by simp [buffers]; omega
  have h := poolAt (m := m) (base := base) (image _ member) i index k inside
  simpa only [dataAt, buffers, List.getElem_map, List.getElem_append_left hk] using h

end BtcLean.Impl.ISA.Core.Legacy
