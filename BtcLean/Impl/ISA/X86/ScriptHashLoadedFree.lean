import BtcLean.Impl.ISA.X86.ScriptHashLoadedHelpers

/-!
  # Free addresses of the concrete memory on x86-64

  A proof can put more objects into the caller's memory if neither the
  loader nor the helper parts use their addresses.

  Checked claims:
  * `free_of`: the loader keeps the caller's bytes in each range that passes
    a check of the addresses. The check does not depend on the script.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify.SequencePool (parts)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8} {x : Word}
  {ranges : List (Nat × Nat)}

/-- The segment touches none of these ranges. -/
def misses (ranges : List (Nat × Nat)) (s : Segment) : Bool :=
  ranges.all fun r => decide (s.start.toNat + s.size ≤ r.1 ∨
    (r.2 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 2 ^ 64))

/-- The ranges lie above the script objects and the witness header, and no
other part of the memory touches them. -/
def Free (ranges : List (Nat × Nat)) : Prop :=
  (∀ r ∈ ranges, 0x20000 ≤ r.1 ∧ (r.2 ≤ 0x3500000 ∨ 0x3600000 ≤ r.1) ∧ r.2 ≤ 2 ^ 63) ∧
    ((parts []).take 7).all (misses ranges) = true ∧
    ((parts []).drop 8).all (misses ranges) = true ∧ helperParts.all (misses ranges) = true

/-- The check looks only at the addresses. -/
instance : Decidable (Free ranges) := inferInstanceAs (Decidable (_ ∧ _))

/-- No segment of the loader touches a free range. -/
private theorem partsMiss (free : Free ranges) (small : pk.length ≤ 10000) :
    (parts pk).all (misses ranges) = true := by
  have within : 7 < (parts pk).length := by
    rw [show (parts pk).length = (parts []).length from rfl]
    decide
  have before : ((parts pk).take 7).all (misses ranges) = true := free.2.1
  have after : ((parts pk).drop 8).all (misses ranges) = true := free.2.2.1
  rw [← List.take_append_drop 7 (parts pk), List.drop_eq_getElem_cons within,
    show (parts pk)[7] = .image 0x10000 (pk.map UInt8.toBitVec).toArray from rfl,
    List.all_append, List.all_cons, before, after]
  simp only [Bool.true_and, Bool.and_true, misses, List.all_eq_true, decide_eq_true_eq,
    Segment.image, List.size_toArray, List.length_map]
  intro r mem
  have := (free.1 r mem).1
  rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
  omega

/-- A segment that misses the ranges does not hold their bytes. -/
private theorem missed {s : Segment} {r : Nat × Nat} (free : Free ranges)
    (miss : misses ranges s = true) (mem : r ∈ ranges) (low : r.1 ≤ x.toNat)
    (high : x.toNat < r.2) :
    s.size ≤ (x - s.start).toNat := by
  have away := of_decide_eq_true (List.all_eq_true.mp miss r mem)
  have place := free.1 r mem
  rw [BitVec.toNat_sub]
  omega

/-- The loader keeps the caller's bytes in the free ranges. -/
theorem free_of (free : Free ranges) (small : pk.length ≤ 10000) {r : Nat × Nat}
    (mem : r ∈ ranges) (low : r.1 ≤ x.toNat) (high : x.toNat < r.2) :
    memory (carried m) empty sig pk x = m x := by
  have place := free.1 r mem
  have page : ¬(x - 0x2000).toNat < 4096 := by
    rw [BitVec.toNat_sub, show (0x2000 : Word).toNat = 0x2000 from rfl]
    omega
  have header := (Core.SequenceWitness.frame (carried m) empty).byte (a := x) (n := 1) (i := 0)
    (separate (by decide) (by omega) (.inl (le_trans (by decide) (place.1.trans low))))
    Nat.one_pos
  rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at header
  refine (Core.LongUnlock.kept ⟨by omega, by omega, by omega⟩).trans ?_
  exact (((ite_eq_right page).trans (Segment.outsideWith fun s listed =>
    missed free (List.all_eq_true.mp (partsMiss free small) s listed) mem low high)).trans
      header).trans (Segment.outsideWith fun s listed =>
        missed free (List.all_eq_true.mp free.2.2.2 s listed) mem low high)

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
