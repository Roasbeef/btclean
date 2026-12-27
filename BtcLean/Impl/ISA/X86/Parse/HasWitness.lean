import BtcLean.Impl.ISA.RV64.Parse.HasWitness
import BtcLean.Impl.ISA.X86.Parse.HashEnv
import BtcLean.Impl.ISA.X86.Parse.InputBatch

/-!
  # The flag for witness data in Core on x86-64

  Checked claims:
  * `leads_hasWitness`: `CTransaction::ComputeHasWitness` tells if an input has
    witness data.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.RV64.Parse (Probe verdict four_of four_rows group_room group_far group_end
  next_group verdict_group quarter)
open BtcLean.Impl.ISA.RV64.Chain (Rows offsets_ne Given some_rows add_sub_cancel_word
  changes_frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v last c z : Word} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {k n : Nat} {es : List Bool}

/-- The function during the search. The inputs end at `last`, and RAX holds the place `c`. -/
structure Search (p : Permissions) (lib : Library) (fs v : Word) (r : Nat → Word) (m : Memory)
    (last c : Word) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code and the constants. -/
  env : HashEnv p lib fs v heap
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 32)
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 24#64
  /-- The end of the inputs. -/
  u6 : u 6 = last
  /-- The current input. -/
  u0 : u 0 = c
  /-- Registers that the function never touches. -/
  kept : Keeps saved u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The return address. -/
  ret : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The copy of the guard. -/
  canary : readLE heap (r 4 - 16#64) 8 = v
  /-- Only the stack changes. -/
  changes : Changes [(r 4 - 24#64, 24)] m heap

/-- The function returns the byte of `b`. -/
abbrev Answered (r : Nat → Word) (f : Flags) (m : Memory) (fs b : Word) : State → Prop :=
  Returned saved ⟨coreAMD64HasWitnessBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)]
    fun q _ => (q 0).truncate 8 = b.truncate 8

/-- The low byte of the low half is the low byte. -/
private theorem word_low (x : Word) :
    (((x.setWidth 32).setWidth 64).truncate 8 : BitVec 8) = x.truncate 8 := by
  simp [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le]

/-- A write of one byte gives that byte. -/
private theorem blend_low (x : Word) (v : BitVec 8) : (blend 8 x v).truncate 8 = v := by
  simp only [blend, show ¬32 ≤ 8 by decide, ite_false]
  ext i hi
  simp

/-- The end of the function. -/
theorem Search.leave (s : Search p lib fs v r m last c u heap) {b : Word}
    (u2 : (u 2).truncate 8 = b.truncate 8) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 183#64, u, g, heap, fs⟩ (Answered r f m fs b) := by
  have ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩ := s
  have code' := env.code .hasWitness
  have guard := env.host.guard
  have value := env.known.value
  x_run code'
  x_run code'
  x_return
  rw [← u2]
  exact word_low _

/-- The function returns true at an input with witness data. -/
theorem Search.found (s : Search p lib fs v r m last c u heap) (before : c ≠ last) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 177#64, u, g, heap, fs⟩ (Answered r f m fs 1#64) := by
  have ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩ := s
  have code' := env.code .hasWitness
  have guard := env.host.guard
  have value := env.known.value
  x_run code'
  x_run code'
  x_return
  rw [word_low, blend_low, ite_eq_right before.symm]
  rfl

/-- The verdict on a list of inputs, from its first input. -/
private theorem verdict_cons (e : Bool) (es : List Bool) :
    verdict (e :: es) = if e then verdict es else 1#64 := by
  cases e <;> simp [verdict]

/-- The function looks at the last input that is left. -/
theorem Search.one {e : Bool} (s : Search p lib fs v r m last c u heap)
    (probe : Probe (user p) c e heap) (before : c ≠ last) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 290#64, u, g, heap, fs⟩
      (Answered r f m fs (verdict [e])) := by
  have ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩ := s
  have object : Shown (reads p) 8 (c + 80#64, 16) := probe.1.1
  have same := probe.2
  have code' := env.code .hasWitness
  x_run code'
  refine leads_branch (fun eq => ?_) fun no => ?_
  · rw [verdict_cons, ite_eq_left (same.mp eq.symm)]
    x_run code' 183
    apply Search.leave (last := last) (c := c) (b := verdict [])
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · simp only [↓readPut]
      rfl
  · rw [verdict_cons, ite_eq_right fun yes => no (same.mpr yes).symm]
    apply Search.found (last := last) (c := c)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · exact before

/-- The function looks at the last two inputs. -/
theorem Search.two {e e1 : Bool} (s : Search p lib fs v r m last c u heap)
    (probe : Probe (user p) c e heap) (probe1 : Probe (user p) (c + 104#64) e1 heap)
    (before : c ≠ last) (before1 : c + 104#64 ≠ last) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 276#64, u, g, heap, fs⟩
      (Answered r f m fs (verdict [e, e1])) := by
  have ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩ := s
  have object : Shown (reads p) 8 (c + 80#64, 16) := probe.1.1
  have same := probe.2
  have code' := env.code .hasWitness
  x_run code'
  refine leads_branch (fun eq => ?_) fun no => ?_
  · rw [verdict_cons, ite_eq_left (same.mp eq.symm)]
    x_run code' 290
    apply Search.one (last := last) (c := c + 104#64)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · exact probe1
    · exact before1
  · rw [verdict_cons, ite_eq_right fun yes => no (same.mpr yes).symm]
    apply Search.found (last := last) (c := c)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · exact before

/-- The function looks at the last three inputs. -/
theorem Search.three {e e1 e2 : Bool} (s : Search p lib fs v r m last c u heap)
    (probe : Probe (user p) c e heap) (probe1 : Probe (user p) (c + 104#64) e1 heap)
    (probe2 : Probe (user p) (c + 208#64) e2 heap)
    (before : c ≠ last) (before1 : c + 104#64 ≠ last) (before2 : c + 208#64 ≠ last) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 262#64, u, g, heap, fs⟩
      (Answered r f m fs (verdict [e, e1, e2])) := by
  have ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩ := s
  have object : Shown (reads p) 8 (c + 80#64, 16) := probe.1.1
  have same := probe.2
  have code' := env.code .hasWitness
  x_run code'
  refine leads_branch (fun eq => ?_) fun no => ?_
  · rw [verdict_cons, ite_eq_left (same.mp eq.symm)]
    x_run code' 276
    have next : c + 104#64 + 104#64 = c + 208#64 := BitVec.add_assoc ..
    apply Search.two (last := last) (c := c + 104#64)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · exact probe1
    · rw [next]
      exact probe2
    · exact before1
    · rw [next]
      exact before2
  · rw [verdict_cons, ite_eq_right fun yes => no (same.mpr yes).symm]
    apply Search.found (last := last) (c := c)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · exact before

/-- At most three inputs are left and RDX holds their number. -/
theorem Search.rest (few : es.length < 4) (s : Search p lib fs v r m last c u heap)
    (probes : Rows (user p) (Probe (user p)) 104 c es heap)
    (end_ : last = c + BitVec.ofNat 64 (104 * es.length))
    (u2 : u 2 = BitVec.ofNat 64 es.length) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 240#64, u, g, heap, fs⟩
      (Answered r f m fs (verdict es)) := by
  have ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩ := s
  have code' := env.code .hasWitness
  have far (o : Nat) (lt : o < 104 * es.length) : c + BitVec.ofNat 64 o ≠ last := by
    rw [end_]
    exact offsets_ne lt (by omega)
  have base (some : 0 < es.length) : c ≠ last := by
    have := far 0 (by omega)
    rwa [BitVec.add_zero] at this
  rcases es with _ | ⟨e, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, es⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    at u2 far base probes
  · x_run code'
    x_run code'
    x_run code' 258
    x_run code' 183
    apply Search.leave (last := last) (c := c) (b := verdict [])
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · simp only [↓readPut]
      rfl
  · x_run code'
    x_run code'
    x_run code' 290
    apply Search.one (last := last) (c := c)
    · exact ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩
    · exact probes.1
    · exact base (by omega)
  · x_run code' 276
    apply Search.two (last := last) (c := c)
    · exact ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩
    · exact probes.1
    · exact probes.2.1
    · exact base (by omega)
    · exact far 104 (by omega)
  · x_run code'
    x_run code' 262
    have next : c + 104#64 + 104#64 = c + 208#64 := BitVec.add_assoc ..
    apply Search.three (last := last) (c := c)
    · exact ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩
    · exact probes.1
    · exact probes.2.1
    · exact next ▸ probes.2.2.1
    · exact base (by omega)
    · exact far 104 (by omega)
    · exact far 208 (by omega)
  · simp only [List.length_cons] at few
    omega

set_option maxRecDepth 65536 in
/-- One round of the search. -/
theorem Search.group {e e1 e2 e3 : Bool} {post : State → Prop}
    (s : Search p lib fs v r m last c u heap)
    (probe : Probe (user p) c e heap) (probe1 : Probe (user p) (c + 104#64) e1 heap)
    (probe2 : Probe (user p) (c + 208#64) e2 heap) (probe3 : Probe (user p) (c + 312#64) e3 heap)
    (before : c ≠ last) (before1 : c + 104#64 ≠ last) (before2 : c + 208#64 ≠ last)
    (before3 : c + 312#64 ≠ last) (u2 : u 2 = z)
    (told : (e && e1 && e2 && e3) = false → ∀ t, Answered r f m fs 1#64 t → post t)
    (next : (e && e1 && e2 && e3) = true → ∀ w q, Search p lib fs v r m last (c + 416#64) w heap →
      w 2 = z → Leads p lib
        ⟨if c + 416#64 = z then coreAMD64HasWitnessBase + 216#64
          else coreAMD64HasWitnessBase + 167#64, w, q, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 167#64, u, g, heap, fs⟩ post := by
  have ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩ := s
  have object : Shown (reads p) 8 (c + 80#64, 16) := probe.1.1
  have object1 : Shown (reads p) 8 (c + 104#64 + 80#64, 16) := probe1.1.1
  have object2 : Shown (reads p) 8 (c + 208#64 + 80#64, 16) := probe2.1.1
  have object3 : Shown (reads p) 8 (c + 312#64 + 80#64, 16) := probe3.1.1
  have same := probe.2
  have same1 := probe1.2
  have same2 := probe2.2
  have same3 := probe3.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at object1 same1 object2 same2 object3 same3
  have code' := env.code .hasWitness
  x_run code'
  refine leads_branch (fun eq => ?_) fun no => ?_
  swap
  · apply fun h => Leads.mono h (told (by
      rw [show e = false from Bool.eq_false_iff.mpr fun yes => no (same.mpr yes).symm]
      rfl))
    apply Search.found (last := last) (c := c)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · exact before
  x_run code'
  refine leads_branch (fun eq1 => ?_) fun no1 => ?_
  swap
  · x_run code' 183
    apply fun h => Leads.mono h (told (by
      rw [show e1 = false from Bool.eq_false_iff.mpr fun yes => no1 (same1.mpr yes).symm]
      simp))
    apply Search.leave (last := last) (c := c + 104#64) (b := 1#64)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · simp only [↓readPut]
      rw [blend_low, ite_eq_right fun h => before1 h.symm]
      rfl
  x_run code'
  refine leads_branch (fun eq2 => ?_) fun no2 => ?_
  swap
  · x_run code' 183
    apply fun h => Leads.mono h (told (by
      rw [show e2 = false from Bool.eq_false_iff.mpr fun yes => no2 (same2.mpr yes).symm]
      simp))
    apply Search.leave (last := last) (c := c + 208#64) (b := 1#64)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · simp only [↓readPut]
      rw [blend_low, ite_eq_right fun h => before2 h.symm]
      rfl
  x_run code'
  refine leads_branch (fun eq3 => ?_) fun no3 => ?_
  swap
  · x_run code' 183
    apply fun h => Leads.mono h (told (by
      rw [show e3 = false from Bool.eq_false_iff.mpr fun yes => no3 (same3.mpr yes).symm]
      simp))
    apply Search.leave (last := last) (c := c + 312#64) (b := 1#64)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
        canary, changes⟩
    · simp only [↓readPut]
      rw [blend_low, ite_eq_right fun h => before3 h.symm]
      rfl
  x_run code'
  have all : (e && e1 && e2 && e3) = true := by
    rw [same.mp eq.symm, same1.mp eq1.symm, same2.mp eq2.symm, same3.mp eq3.symm]
    rfl
  apply next all
  · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
      canary, changes⟩
  · exact u2

set_option maxRecDepth 65536 in
/-- Behind the rounds the function counts the rest. -/
theorem Search.count (few : es.length < 4) (s : Search p lib fs v r m last c u heap)
    (probes : Rows (user p) (Probe (user p)) 104 c es heap)
    (end_ : last = c + BitVec.ofNat 64 (104 * es.length)) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 216#64, u, g, heap, fs⟩
      (Answered r f m fs (verdict es)) := by
  have ⟨env, link, stack, u4, u6, u0, kept, df, ret, canary, changes⟩ := s
  have code' := env.code .hasWitness
  x_run code' 240
  apply Search.rest (last := last) (c := c) few
  · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact, ret,
      canary, changes⟩
  · exact probes
  · exact end_
  · simp only [↓readPut]
    rw [end_, add_sub_cancel_word, input_count (by omega)]

/-- One round, seen from the list. -/
theorem Search.round (many : es.length = n + 4)
    (end_ : last = c + BitVec.ofNat 64 (104 * es.length))
    (s : Search p lib fs v r m last c u heap)
    (probes : Rows (user p) (Probe (user p)) 104 c es heap)
    (room : c.toNat + 104 * es.length < 2 ^ 63) (u2 : u 2 = z)
    (next : ∀ rest, rest.length = n → last = c + 416#64 + BitVec.ofNat 64 (104 * n) →
      Rows (user p) (Probe (user p)) 104 (c + 416#64) rest heap →
      ∀ w q, Search p lib fs v r m last (c + 416#64) w heap → w 2 = z → Leads p lib
        ⟨if c + 416#64 = z then coreAMD64HasWitnessBase + 216#64
          else coreAMD64HasWitnessBase + 167#64, w, q, heap, fs⟩
        (Answered r f m fs (verdict rest))) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 167#64, u, g, heap, fs⟩
      (Answered r f m fs (verdict es)) := by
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
  refine Search.group (f := f) s probe probe1 probe2 probe3 base
    (far 104 (Nat.le_of_ble_eq_true rfl)) (far 208 (Nat.le_of_ble_eq_true rfl))
    (far 312 (Nat.le_of_ble_eq_true rfl)) u2 (fun no t done => ?_) fun yes w q s w2 => ?_
  · rwa [no]
  · rw [yes]
    exact next rest size end_ probes w q s w2

/-- The loop over the rounds, and the rest. -/
theorem Search.groups (some : es.length = 4 * k + n + 4) (less : n < 4)
    (end_ : last = c + BitVec.ofNat 64 (104 * es.length))
    (s : Search p lib fs v r m last c u heap)
    (probes : Rows (user p) (Probe (user p)) 104 c es heap)
    (room : c.toNat + 104 * es.length < 2 ^ 63)
    (u2 : u 2 = c + 416#64 + BitVec.ofNat 64 (416 * k)) :
    Leads p lib ⟨coreAMD64HasWitnessBase + 167#64, u, g, heap, fs⟩
      (Answered r f m fs (verdict es)) := by
  induction k generalizing c u g es with
  | zero =>
    have big : c.toNat + 416 < 2 ^ 64 := by omega
    have room' : (c + 416#64).toNat + 104 * n < 2 ^ 63 := by
      rw [group_room big]
      omega
    refine Search.round (n := n) (by omega) end_ s probes room u2
      fun rest size end_ probes w q s _ => ?_
    rw [ite_eq_left (by simp)]
    subst size
    exact Search.count less s probes end_
  | succ k ih =>
    have big : c.toNat + 416 < 2 ^ 64 := by omega
    have room' : (c + 416#64).toNat + 416 * (k + 1) < 2 ^ 63 ∧
        (c + 416#64).toNat + 104 * (4 * k + n + 4) < 2 ^ 63 := by
      rw [group_room big]
      omega
    refine Search.round (n := 4 * k + n + 4) (by omega) end_ s probes room u2
      fun rest size end_ probes w q s w2 => ?_
    rw [ite_eq_right (some_rows (by decide) room'.1).symm]
    exact ih size (by rw [end_, size]) s probes (by rw [size]; exact room'.2)
      (w2.trans group_end)

set_option maxRecDepth 65536 in
/-- `CTransaction::ComputeHasWitness` tells if an input has witness data. -/
theorem leads_hasWitness (env : HashEnv p lib fs v m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 32))
    (given : Given (user p) 8 (r 7, 24)) (first : readLE m (r 7) 8 = c)
    (second : readLE m (r 7 + 8#64) 8 = c + BitVec.ofNat 64 (104 * es.length))
    (probes : Rows (user p) (Probe (user p)) 104 c es m)
    (room : c.toNat + 104 * es.length < 2 ^ 63) :
    Leads p lib ⟨coreAMD64HasWitnessBase, r, f, m, fs⟩ (Answered r f m fs (verdict es)) := by
  have guard := env.host.guard
  have value := env.known.value
  have ⟨shown, fixed⟩ := given
  have object : Shown (reads p) 8 (r 7, 24) := shown
  have apart : Apart (r 4 - 24#64, 32) (r 7, 24) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have changes : Changes [(r 4 - 24#64, 24)] m (storeLE 8 m (r 4 + -16#64) v) := by region
  have code' := env.code .hasWitness
  x_run code'
  rw [add_sub_cancel_word, input_count (by omega), quarter (by omega)]
  refine leads_branch (fun few => ?_) fun many => ?_
  · rw [toInt_small (by omega)] at few
    apply Search.rest (last := c + BitVec.ofNat 64 (104 * es.length)) (c := c) (by omega)
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps,
        by x_fact, by x_fact, by x_fact, changes⟩
    · exact probes
    · rfl
    · simp only [↓readPut]
  · rw [toInt_small (by omega)] at many
    x_run code' 167
    apply Search.groups (k := es.length / 4 - 1) (n := es.length % 4) (c := c)
      (last := c + BitVec.ofNat 64 (104 * es.length)) (by omega) (Nat.mod_lt _ (by decide)) rfl
    · exact ⟨env, link, stack, by x_fact, by x_fact, by x_fact, by x_keeps,
        by x_fact, by x_fact, by x_fact, changes⟩
    · exact probes
    · exact room
    · simp only [↓readPut]
      have some : 0 < es.length / 4 := by omega
      have split : es.length / 4 = es.length / 4 - 1 + 1 := by omega
      have scaled (x : Word) : (x + (x + x <<< 1) <<< 2) <<< 5 + c = c + 416#64 * x := by
        bv_omega
      rw [scaled, ← show BitVec.ofNat 64 416 = (416#64) from rfl, ← BitVec.ofNat_mul,
        BitVec.add_assoc, ← BitVec.ofNat_add, show 416 * (es.length / 4) =
          416 + 416 * (es.length / 4 - 1) by omega]

end BtcLean.Impl.ISA.X86.Parse
