import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Parse.Seek

/-!
  # The last inputs of the search for witness data in Core on RV64

  Checked claims:
  * `Seek.one`, `Seek.two`, `Seek.three`: the search in one, two and three inputs.
  * `Seek.rest`: the search in fewer than four inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {cell last c a : Word} {m heap : Memory}
  {r u : Nat → Word} {n : Nat} {e e1 e2 : Bool}

/-- The answer: true if one witness stack is not empty. -/
def verdict (es : List Bool) : Word := if es.all id then 0#64 else 1#64

set_option maxRecDepth 65536 in
/-- The search in one input. -/
theorem Seek.one (s : Seek p lib cell r m last c u heap) (probe : Probe p c e heap)
    (before : c ≠ last) :
    Leads p lib ⟨coreRV64HasWitnessBase + 170#64, u, heap⟩ (Sought r m (verdict [e])) := by
  have parts := s
  obtain ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, -⟩ := parts
  obtain ⟨⟨shown, fixed⟩, same⟩ := probe
  have code' := env.code .hasWitness
  rv_run code' 120
  refine leads_branch (fun eq => ?_) fun no => ?_
  · rw [same.mp eq]
    refine Seek.leave (last := last) (c := c) ⟨env, link, stack, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ (by rv_fact; rfl)
  · rw [Bool.eq_false_iff.mpr fun yes => no (same.mpr yes)]
    rv_run code' 120
    rw [ite_eq_left (some_left before)]
    refine Seek.leave (last := last - c) (c := c) ⟨env, link, stack, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ (by rv_fact; rfl)

set_option maxRecDepth 65536 in
/-- The search in two inputs. -/
theorem Seek.two (s : Seek p lib cell r m last c u heap) (probe : Probe p c e heap)
    (probe1 : Probe p (c + 104#64) e1 heap) (before : c ≠ last) (before1 : c + 104#64 ≠ last) :
    Leads p lib ⟨coreRV64HasWitnessBase + 200#64, u, heap⟩ (Sought r m (verdict [e, e1])) := by
  have parts := s
  obtain ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, -⟩ := parts
  obtain ⟨⟨shown, fixed⟩, same⟩ := probe
  have code' := env.code .hasWitness
  rv_run code' 112 170
  refine leads_branch (fun eq => ?_) fun no => ?_
  · rw [same.mp eq]
    rv_run code' 112 170
    exact Seek.one (last := last) (c := c + 104#64) ⟨env, link, stack, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ probe1 before1
  · rw [Bool.eq_false_iff.mpr fun yes => no (same.mpr yes)]
    exact Seek.found (last := last) (c := c) ⟨env, link, stack, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ before

set_option maxRecDepth 65536 in
/-- The search in three inputs. -/
theorem Seek.three (s : Seek p lib cell r m last c u heap) (probe : Probe p c e heap)
    (probe1 : Probe p (c + 104#64) e1 heap) (probe2 : Probe p (c + 208#64) e2 heap)
    (before : c ≠ last) (before1 : c + 104#64 ≠ last) (before2 : c + 208#64 ≠ last)
    (u14 : u 14 = last - c) :
    Leads p lib ⟨coreRV64HasWitnessBase + 188#64, u, heap⟩
      (Sought r m (verdict [e, e1, e2])) := by
  have parts := s
  obtain ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, -⟩ := parts
  obtain ⟨⟨shown, fixed⟩, same⟩ := probe
  have code' := env.code .hasWitness
  rv_run code' 116 200
  refine leads_branch (fun eq => ?_) fun no => ?_
  · rw [same.mp eq]
    rv_run code' 116 200
    exact Seek.two (last := last) (c := c + 104#64) ⟨env, link, stack, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ probe1
      (by rwa [BitVec.add_assoc]) before1 (by rwa [BitVec.add_assoc])
  · rw [Bool.eq_false_iff.mpr fun yes => no (same.mpr yes)]
    exact Seek.told (last := last) (c := c) ⟨env, link, stack, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ before (by rv_fact)

/-- The place of the next input. -/
theorem next_input : c + BitVec.ofNat 64 (104 * (n + 1)) =
    c + 104#64 + BitVec.ofNat 64 (104 * n) :=
  next_rows.trans (BitVec.add_assoc ..).symm

set_option maxRecDepth 65536 in
/-- The search in fewer than four inputs. -/
theorem Seek.rest {es : List Bool} (few : es.length < 4)
    (s : Seek p lib cell r m (c + BitVec.ofNat 64 (104 * es.length)) c u heap)
    (probes : Rows p (Probe p) 104 c es heap)
    (room : c.toNat + 104 * es.length < 2 ^ 63)
    (u13 : u 13 = BitVec.ofNat 64 es.length) (u14 : u 14 = BitVec.ofNat 64 (104 * es.length)) :
    Leads p lib ⟨coreRV64HasWitnessBase + 150#64, u, heap⟩ (Sought r m (verdict es)) := by
  have parts := s
  obtain ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, -⟩ := parts
  have code' := env.code .hasWitness
  match es, few with
  | [], _ =>
    rw [show BitVec.ofNat 64 ([] : List Bool).length = 0#64 from rfl] at u13
    rv_run code' 120
    rv_run code' 120
    rv_run code' 120
    exact Seek.leave (c := c) (v := verdict [])
      (last := c + BitVec.ofNat 64 (104 * ([] : List Bool).length))
      ⟨env, link, stack, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ (by rv_fact; rfl)
  | [e], _ =>
    rw [show BitVec.ofNat 64 [e].length = 1#64 from rfl] at u13
    rv_run code' 120 170
    rv_run code' 120 170
    rv_run code' 120 170
    exact Seek.one (c := c) ⟨env, link, stack, by rv_fact, by rv_fact; rfl,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ probes.1
        (some_rows (by decide) room).symm
  | [e, e1], _ =>
    rw [show BitVec.ofNat 64 [e, e1].length = 2#64 from rfl] at u13
    rv_run code' 200
    refine Seek.two (c := c) ⟨env, link, stack, by rv_fact, by rv_fact; rfl,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ probes.1 probes.2.1
      (some_rows (by decide) room).symm (more_rows (by decide) room).symm
  | [e, e1, e2], _ =>
    rw [show BitVec.ofNat 64 [e, e1, e2].length = 3#64 from rfl] at u13
    rv_run code' 188
    rv_run code' 188
    refine Seek.three (c := c) ⟨env, link, stack, by rv_fact, by rv_fact; rfl,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ probes.1 probes.2.1 ?_
      (some_rows (by decide) room).symm (more_rows (by decide) room).symm ?_ ?_
    · have := probes.2.2.1
      rwa [BitVec.add_assoc] at this
    · exact offsets_ne (b := c) (o := 208) (q := 312) (by omega) (by decide)
    · rw [add_sub_cancel_word]
      exact u14
  | _ :: _ :: _ :: _ :: _, few => exact absurd few (by simp)

end BtcLean.Impl.ISA.RV64.Parse
