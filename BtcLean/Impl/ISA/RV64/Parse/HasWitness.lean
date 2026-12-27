import BtcLean.Impl.ISA.RV64.Parse.InputBatch
import BtcLean.Impl.ISA.RV64.Parse.SeekRest

/-!
  # The flag for witness data in Core on RV64

  Checked claims:
  * `Seek.group`: one round of the search looks at four inputs.
  * `Seek.groups`: the loop over the rounds.
  * `leads_hasWitness`: `CTransaction::ComputeHasWitness` tells if an input has
    witness data.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {cell last c a z : Word} {m heap : Memory}
  {r u : Nat → Word} {n k : Nat} {e e1 e2 e3 : Bool} {es : List Bool}

set_option maxRecDepth 65536 in
/-- One round of the search. -/
theorem Seek.group {post : State → Prop} (s : Seek p lib cell r m last c u heap)
    (probe : Probe p c e heap) (probe1 : Probe p (c + 104#64) e1 heap)
    (probe2 : Probe p (c + 208#64) e2 heap) (probe3 : Probe p (c + 312#64) e3 heap)
    (before : c ≠ last) (before1 : c + 104#64 ≠ last) (before2 : c + 208#64 ≠ last)
    (before3 : c + 312#64 ≠ last) (u12 : u 12 = z) (u10 : u 10 = 5675921253449092805#64)
    (told : (e && e1 && e2 && e3) = false → ∀ t, Sought r m 1#64 t → post t)
    (next : (e && e1 && e2 && e3) = true → ∀ w, Seek p lib cell r m last (c + 416#64) w heap →
      w 12 = z → w 10 = 5675921253449092805#64 → Leads p lib
        ⟨if c + 416#64 = z then coreRV64HasWitnessBase + 138#64
          else coreRV64HasWitnessBase + 104#64, w, heap⟩ post) :
    Leads p lib ⟨coreRV64HasWitnessBase + 104#64, u, heap⟩ post := by
  have parts := s
  obtain ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, -⟩ := parts
  obtain ⟨⟨shown, fixed⟩, same⟩ := probe
  obtain ⟨⟨shown1, fixed1⟩, same1⟩ := probe1
  obtain ⟨⟨shown2, fixed2⟩, same2⟩ := probe2
  obtain ⟨⟨shown3, fixed3⟩, same3⟩ := probe3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at shown1 same1 shown2 same2 shown3 same3
  have code' := env.code .hasWitness
  rv_run code' 112
  refine leads_branch (fun eq => ?_) fun no => ?_
  swap
  · refine (Seek.found (last := last) (c := c) ⟨env, link, stack, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ before).mono (told ?_)
    rw [Bool.eq_false_iff.mpr fun yes => no (same.mpr yes)]
    rfl
  rv_run code' 214
  refine leads_branch (fun eq1 => ?_) fun no => ?_
  swap
  · rv_run code' 120
    rw [ite_eq_left (some_left before1)]
    refine (Seek.leave (last := last) (c := c) (v := 1#64) ⟨env, link, stack, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ (by rv_fact)).mono
      (told ?_)
    rw [Bool.eq_false_iff.mpr fun yes => no (same1.mpr yes)]
    simp
  rv_run code' 228
  refine leads_branch (fun eq2 => ?_) fun no => ?_
  swap
  · rv_run code' 120
    rw [ite_eq_left (some_left before2)]
    refine (Seek.leave (last := last) (c := c) (v := 1#64) ⟨env, link, stack, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ (by rv_fact)).mono
      (told ?_)
    rw [Bool.eq_false_iff.mpr fun yes => no (same2.mpr yes)]
    simp
  rv_run code' 242
  refine leads_branch (fun eq3 => ?_) fun no => ?_
  swap
  · rv_run code' 120
    rw [ite_eq_left (some_left before3)]
    refine (Seek.leave (last := last) (c := c) (v := 1#64) ⟨env, link, stack, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_keeps, s1, sg, s.changes⟩ (by rv_fact)).mono
      (told ?_)
    rw [Bool.eq_false_iff.mpr fun yes => no (same3.mpr yes)]
    simp
  rv_run code' 104 138
  exact next (by rw [same.mp eq, same1.mp eq1, same2.mp eq2, same3.mp eq3]; rfl) _
    ⟨env, link, stack, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps, s1, sg,
      s.changes⟩ (by rv_fact) (by rv_fact)

/-- The place behind four inputs. -/
theorem next_group : c + BitVec.ofNat 64 (104 * (n + 4)) =
    c + 416#64 + BitVec.ofNat 64 (104 * n) := by
  rw [BitVec.add_assoc, Nat.mul_add, Nat.add_comm, BitVec.ofNat_add]

/-- One round decides or leaves the question to the other inputs. -/
theorem verdict_group : verdict (e :: e1 :: e2 :: e3 :: es) =
    if e && e1 && e2 && e3 then verdict es else 1#64 := by
  cases e <;> cases e1 <;> cases e2 <;> cases e3 <;> rfl

set_option maxRecDepth 65536 in
/-- Behind the rounds the function counts the rest. -/
theorem Seek.count (few : es.length < 4)
    (s : Seek p lib cell r m (c + BitVec.ofNat 64 (104 * es.length)) c u heap)
    (probes : Rows p (Probe p) 104 c es heap) (room : c.toNat + 104 * es.length < 2 ^ 63)
    (u10 : u 10 = 5675921253449092805#64) :
    Leads p lib ⟨coreRV64HasWitnessBase + 138#64, u, heap⟩ (Sought r m (verdict es)) := by
  have parts := s
  obtain ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, -⟩ := parts
  have code' := env.code .hasWitness
  rv_run code' 150
  rw [add_sub_cancel_word, input_count (by omega)]
  exact Seek.rest few ⟨env, link, stack, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_keeps, s1, sg, s.changes⟩ probes room (by rv_fact) (by rv_fact)

/-- A list of at least four elements. -/
theorem four_of (many : es.length = n + 4) :
    ∃ e e1 e2 e3 rest, es = e :: e1 :: e2 :: e3 :: rest ∧ rest.length = n := by
  match es, many with
  | e :: e1 :: e2 :: e3 :: rest, many =>
    refine ⟨e, e1, e2, e3, rest, rfl, ?_⟩
    simp only [List.length_cons] at many
    omega

/-- Four probes and the others. -/
theorem four_rows (probes : Rows p (Probe p) 104 c (e :: e1 :: e2 :: e3 :: es) heap) :
    Probe p c e heap ∧ Probe p (c + 104#64) e1 heap ∧ Probe p (c + 208#64) e2 heap ∧
      Probe p (c + 312#64) e3 heap ∧ Rows p (Probe p) 104 (c + 416#64) es heap := by
  obtain ⟨probe, probe1, probe2, probe3, probes⟩ := probes
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at probe1 probe2 probe3 probes
  exact ⟨probe, probe1, probe2, probe3, probes⟩

/-- Behind four inputs. -/
theorem group_room (small : c.toNat + 416 < 2 ^ 64) : (c + 416#64).toNat = c.toNat + 416 := by
  rw [BitVec.toNat_add, show (416#64).toNat = 416 from rfl]
  omega

/-- The end lies behind the next four inputs. -/
theorem group_far {o : Nat} (lt : o < 416) (room : c.toNat + 104 * (n + 4) < 2 ^ 63) :
    c + BitVec.ofNat 64 o ≠ c + BitVec.ofNat 64 (104 * (n + 4)) :=
  offsets_ne (Nat.lt_of_lt_of_le lt (by omega))
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans room (by decide)))

/-- The end of the rounds. -/
theorem group_end : c + BitVec.ofNat 64 (416 * (n + 1)) =
    c + 416#64 + BitVec.ofNat 64 (416 * n) := by
  rw [Nat.mul_add, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]

/-- One round, seen from the list. -/
theorem Seek.round (many : es.length = n + 4) (end_ : last = c + BitVec.ofNat 64 (104 * es.length))
    (s : Seek p lib cell r m last c u heap) (probes : Rows p (Probe p) 104 c es heap)
    (room : c.toNat + 104 * es.length < 2 ^ 63) (u12 : u 12 = z)
    (u10 : u 10 = 5675921253449092805#64)
    (next : ∀ rest, rest.length = n → last = c + 416#64 + BitVec.ofNat 64 (104 * n) →
      Rows p (Probe p) 104 (c + 416#64) rest heap →
      ∀ w, Seek p lib cell r m last (c + 416#64) w heap → w 12 = z →
      w 10 = 5675921253449092805#64 → Leads p lib
        ⟨if c + 416#64 = z then coreRV64HasWitnessBase + 138#64
          else coreRV64HasWitnessBase + 104#64, w, heap⟩ (Sought r m (verdict rest))) :
    Leads p lib ⟨coreRV64HasWitnessBase + 104#64, u, heap⟩ (Sought r m (verdict es)) := by
  obtain ⟨e, e1, e2, e3, rest, eq, size⟩ := four_of many
  rw [many] at end_ room
  subst eq
  obtain ⟨probe, probe1, probe2, probe3, probes⟩ := four_rows probes
  have far (o : Nat) (lt : o < 416) : c + BitVec.ofNat 64 o ≠ last := by
    rw [end_]
    exact group_far lt room
  have base : c ≠ last := by
    have := far 0 (Nat.le_of_ble_eq_true rfl)
    rwa [BitVec.add_zero] at this
  rw [next_group] at end_
  rw [verdict_group]
  refine Seek.group s probe probe1 probe2 probe3 base
    (far 104 (Nat.le_of_ble_eq_true rfl)) (far 208 (Nat.le_of_ble_eq_true rfl))
    (far 312 (Nat.le_of_ble_eq_true rfl)) u12 u10 (fun no t done => ?_) fun yes w s w12 w10 => ?_
  · rwa [no]
  · rw [yes]
    exact next rest size end_ probes w s w12 w10

/-- The loop over the rounds, and the rest. -/
theorem Seek.groups (few : es.length = 4 * k + n + 4) (less : n < 4)
    (end_ : last = c + BitVec.ofNat 64 (104 * es.length))
    (s : Seek p lib cell r m last c u heap) (probes : Rows p (Probe p) 104 c es heap)
    (room : c.toNat + 104 * es.length < 2 ^ 63)
    (u12 : u 12 = c + 416#64 + BitVec.ofNat 64 (416 * k)) (u10 : u 10 = 5675921253449092805#64) :
    Leads p lib ⟨coreRV64HasWitnessBase + 104#64, u, heap⟩ (Sought r m (verdict es)) := by
  induction k generalizing c u es with
  | zero =>
    have big : c.toNat + 416 < 2 ^ 64 := by omega
    have room' : (c + 416#64).toNat + 104 * n < 2 ^ 63 := by
      rw [group_room big]
      omega
    refine Seek.round (n := n) (by omega) end_ s probes room u12 u10
      fun rest size end_ probes w s _ w10 => ?_
    rw [ite_eq_left (by simp)]
    subst size end_
    exact Seek.count less s probes room' w10
  | succ k ih =>
    have big : c.toNat + 416 < 2 ^ 64 := by omega
    have room' : (c + 416#64).toNat + 416 * (k + 1) < 2 ^ 63 ∧
        (c + 416#64).toNat + 104 * (4 * k + n + 4) < 2 ^ 63 := by
      rw [group_room big]
      omega
    refine Seek.round (n := 4 * k + n + 4) (by omega) end_ s probes room u12 u10
      fun rest size end_ probes w s w12 w10 => ?_
    rw [ite_eq_right (some_rows (by decide) room'.1).symm]
    exact ih size (by rw [end_, size]) s probes (by rw [size]; exact room'.2)
      (w12.trans group_end) w10

/-- The number of rounds. -/
theorem quarter (small : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).sshiftRight 2 = BitVec.ofNat 64 (n / 4) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small small, toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  omega

set_option maxRecDepth 65536 in
/-- `CTransaction::ComputeHasWitness` tells if an input has witness data. -/
theorem leads_hasWitness (env : HashEnv p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32)) (given : Given p 8 (r 10, 24))
    (first : readLE m (r 10) 8 = c)
    (second : readLE m (r 10 + 8#64) 8 = c + BitVec.ofNat 64 (104 * es.length))
    (probes : Rows p (Probe p) 104 c es m)
    (room : c.toNat + 104 * es.length < 2 ^ 63) :
    Leads p lib ⟨coreRV64HasWitnessBase, r, m⟩ (Sought r m (verdict es)) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have ⟨shown, fixed⟩ := given
  have ⟨words, _, _⟩ := env.rows.words
  have ⟨wordShown, wordFixed, word⟩ := words
  have code' := env.code .hasWitness
  rv_run code' 104 150
  rw [add_sub_cancel_word, input_count (by omega), quarter (by omega)]
  refine leads_branch (fun few => ?_) fun many => ?_
  · rw [toInt_small (by omega)] at few
    exact Seek.rest (c := c) (by omega) ⟨env, link, stack, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps, by rv_fact, by rv_fact, by region⟩ probes room (by rv_fact)
      (by rv_fact)
  · rw [toInt_small (by omega)] at many
    rv_run code' 104
    refine Seek.groups (k := es.length / 4 - 1) (n := es.length % 4) (c := c) (by omega)
      (Nat.mod_lt _ (by decide)) rfl ⟨env, link, stack, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps, by rv_fact, by rv_fact, by region⟩ probes room ?_ (by rv_fact)
    simp only [↓readPut]
    rw [show (416#64) = BitVec.ofNat 64 416 from rfl, ← BitVec.ofNat_mul, ← group_end,
      BitVec.add_comm, Nat.mul_comm, Nat.sub_add_cancel (by omega)]

end BtcLean.Impl.ISA.RV64.Parse
