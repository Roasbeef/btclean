import BtcLean.Impl.ISA.RV64.CoreScriptHashLoadedLayout

/-!
  # Free addresses of the concrete memory on RV64

  A proof can put more objects into the caller's memory if the loader does
  not use their addresses.

  Checked claims:
  * `free_of`: the loader keeps the caller's bytes in each range that passes
    a check of the addresses. The check does not depend on the scripts.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8} {x : Word}
  {ranges : List (Nat × Nat)}

/-- The segment touches none of these ranges. -/
def misses (ranges : List (Nat × Nat)) (s : Segment) : Bool :=
  ranges.all fun r => decide (s.start.toNat + s.size ≤ r.1 ∨
    (r.2 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 2 ^ 64))

/-- The ranges lie above the script objects and beside the bytes of the
unlocking script, and no other part of the memory
touches them. -/
def Free (ranges : List (Nat × Nat)) : Prop :=
  (∀ r ∈ ranges, 0x20000 ≤ r.1 ∧ (r.2 ≤ 0x3500000 ∨ 0x3600000 ≤ r.1) ∧ r.2 ≤ 2 ^ 63) ∧
    ((parts true []).take 6).all (misses ranges) = true ∧
    ((parts false []).take 6).all (misses ranges) = true ∧
    ((parts true []).drop 7).all (misses ranges) = true

/-- The check looks only at the addresses. -/
instance : Decidable (Free ranges) := inferInstanceAs (Decidable (_ ∧ _))

/-- No segment of the loader touches a free range. -/
private theorem partsMiss (free : Free ranges) (small : pk.length ≤ 10000) :
    (parts empty pk).all (misses ranges) = true := by
  have within : 6 < (parts empty pk).length := by
    rw [show (parts empty pk).length = (parts true []).length from rfl]
    decide
  have before : ((parts empty pk).take 6).all (misses ranges) = true := by
    cases empty
    · exact free.2.2.1
    · exact free.2.1
  have after : ((parts empty pk).drop 7).all (misses ranges) = true := free.2.2.2
  rw [← List.take_append_drop 6 (parts empty pk), List.drop_eq_getElem_cons within,
    show (parts empty pk)[6] = .image 0x10000 (pk.map UInt8.toBitVec).toArray from rfl,
    List.all_append, List.all_cons, before, after]
  simp only [Bool.true_and, Bool.and_true, misses, List.all_eq_true, decide_eq_true_eq,
    Segment.image, List.size_toArray, List.length_map]
  intro r mem
  have := (free.1 r mem).1
  rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
  omega

/-- The loader keeps the caller's bytes in the free ranges. -/
theorem free_of (free : Free ranges) (small : pk.length ≤ 10000) {r : Nat × Nat}
    (mem : r ∈ ranges) (low : r.1 ≤ x.toNat) (high : x.toNat < r.2) :
    memory m empty sig pk x = m x := by
  have place := free.1 r mem
  have page : ¬(x - 0x2000).toNat < 4096 := by
    rw [BitVec.toNat_sub, show (0x2000 : Word).toNat = 0x2000 from rfl]
    omega
  refine (Core.LongUnlock.kept (by unfold Core.LongUnlock.Away; omega)).trans
    ((ite_eq_right page).trans (Segment.outsideWith fun s listed => ?_))
  have away := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (partsMiss free small) s listed) r mem)
  rw [BitVec.toNat_sub]
  omega

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
