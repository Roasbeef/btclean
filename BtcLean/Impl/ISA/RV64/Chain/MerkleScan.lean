import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame

/-!
  # The search for equal neighbours in Core's merkle computation on RV64

  A block with two equal neighbours in a level can have the same root as
  another list of transactions. If the caller asks for it, every round first
  compares the hashes of each pair.

  Checked claims:
  * `scanLoop`: the flag is set exactly if it was set before or if the level
    has a pair of equal hashes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell v b c : Word}
  {n cap size : Nat} {m heap : Memory} {r u : Nat → Word} {xs : List Hash256} {f : Bool}

/-- The rest of a level behind the pair `i`. -/
theorem scan_next {i : Nat} (lt : 2 * i + 1 < xs.length) : levelMutation (xs.drop (2 * i)) =
    ((xs[2 * i] == xs[2 * i + 1]) || levelMutation (xs.drop (2 * (i + 1)))) := by
  rw [List.drop_eq_getElem_cons (by omega : 2 * i < xs.length), List.drop_eq_getElem_cons lt,
    levelMutation, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]

/-- A single hash has no neighbour. -/
theorem scan_end {i : Nat} (le : xs.length ≤ 2 * i + 1) :
    levelMutation (xs.drop (2 * i)) = false := by
  have : (xs.drop (2 * i)).length ≤ 1 := by rw [List.length_drop]; omega
  match xs.drop (2 * i), this with
  | [], _ => rfl
  | [_], _ => rfl

/-- Equal bytes in memory mean equal hashes. -/
theorem equal_hashes {x y : Hash256} {a d : Word} (one : Spells a x.bytes heap)
    (two : Spells d y.bytes heap) : Copy heap heap a d 32 ↔ x = y := by
  have lx : x.bytes.length = 32 := x.length_val
  have ly : y.bytes.length = 32 := y.length_val
  constructor
  · intro same
    refine Subtype.ext (List.ext_getElem (lx.trans ly.symm) fun i lt lt' => ?_)
    have := same i (lx ▸ lt)
    rw [show heap (a + BitVec.ofNat 64 i) = _ from one i lt,
      show heap (d + BitVec.ofNat 64 i) = _ from two i lt'] at this
    exact UInt8.toBitVec_inj.mp this
  · rintro rfl i lt
    exact (one i (lx ▸ lt)).trans (two i (lx ▸ lt)).symm

/-- The state in front of the pair `i`. The flag `g` covers the pairs before. -/
structure Scanning (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v b : Word)
    (n cap : Nat) (r : Nat → Word) (m : Memory) (c : Word) (size : Nat) (xs : List Hash256)
    (f : Bool) (i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : RootSaved p lib cell r heap
  /-- The vector. -/
  level : Level p H v b n cap r m c size xs heap
  /-- The registers and the flag. -/
  regs : ∃ g, RootRegs cell v c g r u ∧
    (g || levelMutation (xs.drop (2 * i))) = (f || levelMutation xs)
  /-- The number of hashes. -/
  u9 : u 9 = BitVec.ofNat 64 xs.length
  /-- The end of the hashes. -/
  u26 : u 26 = c + BitVec.ofNat 64 (32 * xs.length)
  /-- The pair. -/
  u8 : u 8 = c + BitVec.ofNat 64 (64 * i)
  /-- The end of the pairs. -/
  u25 : u 25 = c + BitVec.ofNat 64 (64 * (xs.length / 2))

set_option maxRecDepth 65536 in
/-- The step to the next pair. -/
theorem scanTail {i : Nat} {g : Bool} (lt : 2 * i + 1 < xs.length)
    (saved : RootSaved p lib cell r heap) (level : Level p H v b n cap r m c size xs heap)
    (regs : RootRegs cell v c g r u)
    (flag : (g || levelMutation (xs.drop (2 * (i + 1)))) = (f || levelMutation xs))
    (u9 : u 9 = BitVec.ofNat 64 xs.length) (u26 : u 26 = c + BitVec.ofNat 64 (32 * xs.length))
    (u8 : u 8 = c + BitVec.ofNat 64 (64 * i))
    (u25 : u 25 = c + BitVec.ofNat 64 (64 * (xs.length / 2))) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 272#64, u, heap⟩ fun t =>
      t.pc = (if i + 1 = xs.length / 2 then coreRV64ComputeMerkleRootBase + 280#64
        else coreRV64ComputeMerkleRootBase + 250#64) ∧
      Scanning p lib H cell v b n cap r m c size xs f (i + 1) t.regs t.mem := by
  have code := saved.code
  obtain ⟨u2, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := code .computeMerkleRoot
  have step : c + (BitVec.ofNat 64 (64 * i) + 64#64) = c + BitVec.ofNat 64 (64 * (i + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have wrap := level.row.wrap
  have fit := level.row.fit
  rv_run code' 250 280
  rw [step]
  have done : Scanning p lib H cell v b n cap r m c size xs f (i + 1)
      (Btcd.RiscV.put u 8 (c + BitVec.ofNat 64 (64 * (i + 1)))) heap := by
    refine ⟨saved, level, ⟨g, ?_, flag⟩, ?_, ?_, ?_, ?_⟩
    · constructor <;> rv_fact
    all_goals rv_fact
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨?_, done⟩
    by_cases end_ : i + 1 = xs.length / 2
    · rw [ite_eq_left end_]
      rfl
    · exact absurd yes.symm (offsets_ne (by omega) (by omega))
  · refine .done ⟨?_, done⟩
    rw [ite_eq_right fun end_ => no (by rw [end_])]
    rfl

set_option maxRecDepth 65536 in
/-- One pair. -/
theorem scanStep {i : Nat} (cover : lib.Covers (compareLibrary p))
    (site : RootSite p H v b n cap r m)
    (lt : 2 * i + 1 < xs.length) (now : Scanning p lib H cell v b n cap r m c size xs f i u heap) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 250#64, u, heap⟩ fun t =>
      t.pc = (if i + 1 = xs.length / 2 then coreRV64ComputeMerkleRootBase + 280#64
        else coreRV64ComputeMerkleRootBase + 250#64) ∧
      Scanning p lib H cell v b n cap r m c size xs f (i + 1) t.regs t.mem := by
  obtain ⟨saved, level, ⟨g, regs, flag⟩, u9, u26, u8, u25⟩ := now
  have site' := site
  obtain ⟨link, stack, vector, result, flagPlace, stackTaken, vectorTaken, resultTaken, one, two,
    three, four, five, six, small, r11⟩ := site'
  have saved' := saved
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg⟩ := saved'
  have regs' := regs
  obtain ⟨u2, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs'
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .computeMerkleRoot
  have fit := level.row.fit
  have left : Shown p.readable 1 (c + BitVec.ofNat 64 (64 * i), 32) :=
    shown_slice level.row.own.toShown (by omega)
  have right : Shown p.readable 1 (c + BitVec.ofNat 64 (64 * i + 32), 32) :=
    shown_slice level.row.own.toShown (by omega)
  have offRow : Apart (r 2 - 4320#64, 4320) (c, 32 * size) :=
    (level.apart stackTaken two.symm).symm
  have below : Part (r 2 - 112#64 - 4096#64, 4096) (r 2 - 4320#64, 4320) := by region
  have offLeft : Apart (r 2 - 112#64 - 4096#64, 4096) (c + BitVec.ofNat 64 (64 * i), 32) :=
    (offRow.mono below).mono_right (part_slice (by omega))
  have offRight : Apart (r 2 - 112#64 - 4096#64, 4096) (c + BitVec.ofNat 64 (64 * i + 32), 32) :=
    (offRow.mono below).mono_right (part_slice (by omega))
  rw [BitVec.ofNat_add] at right offRight
  rv_run code' 272
  rv_call (leads_equalBytes (n := 32) (al := 1) (be := 1) cover) with q out changes _
  rename_i answer
  have hashes := equal_hashes (level.row.row (2 * i) (by omega)) (level.row.row (2 * i + 1) lt)
  rw [word, word, show 32 * (2 * i) = 64 * i by omega,
    show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at hashes
  have level := level.quiet site changes below
  have saved := saved.changed changes host code
    (by simp only [List.mem_singleton, forall_eq]; region)
    (by simp only [List.mem_singleton, forall_eq]; region)
  have tail := scan_next lt
  rv_run code' 272
  refine leads_branch (fun eq => ?_) fun ne => ?_
  · rv_run code' 272
    refine scanTail (g := true) lt saved level ?_ ?_ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
      rfl
    · have : (xs[2 * i] == xs[2 * i + 1]) = true := beq_iff_eq.mpr (hashes.mp (answer.1.mp eq))
      rw [← flag, tail, this, Bool.true_or, Bool.or_true]
    all_goals rv_fact
  · refine scanTail (g := g) lt saved level ?_ ?_ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    · have : (xs[2 * i] == xs[2 * i + 1]) = false :=
        beq_eq_false_iff_ne.mpr fun same => ne (answer.1.mpr (hashes.mpr same))
      rw [← flag, tail, this, Bool.false_or]
    all_goals rv_fact

/-- All pairs of a level. -/
theorem scanLoop {i j : Nat} (cover : lib.Covers (compareLibrary p))
    (site : RootSite p H v b n cap r m) (more : i + (j + 1) = xs.length / 2)
    (now : Scanning p lib H cell v b n cap r m c size xs f i u heap) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 250#64, u, heap⟩
      (Reached (coreRV64ComputeMerkleRootBase + 280#64) fun u heap =>
        RootSaved p lib cell r heap ∧ Level p H v b n cap r m c size xs heap ∧
        RootRegs cell v c (f || levelMutation xs) r u ∧
        u 9 = BitVec.ofNat 64 xs.length ∧ u 26 = c + BitVec.ofNat 64 (32 * xs.length)) := by
  induction j generalizing i u heap with
  | zero =>
    refine (scanStep cover site (by omega) now).mono fun t done => ?_
    rw [ite_eq_left more] at done
    obtain ⟨pc, saved, level, ⟨g, regs, flag⟩, u9, u26, _, _⟩ := done
    rw [scan_end (by omega), Bool.or_false] at flag
    exact ⟨pc, saved, level, flag ▸ regs, u9, u26⟩
  | succ j ih =>
    refine (scanStep cover site (by omega) now).bind fun t done => ?_
    rw [ite_eq_right (by omega)] at done
    obtain ⟨pc, u, heap⟩ := t
    obtain ⟨rfl, now⟩ := done
    exact ih (by omega) now

/-- The whole search. The flag stays the same if the caller does not ask for
it. -/
def scanned (r12 : Word) (f : Bool) (xs : List Hash256) : Bool :=
  if r12 = 0#64 then f else f || levelMutation xs

/-- The two ways to go on. -/
abbrev parted (xs : List Hash256) : Word :=
  if xs.length % 2 = 0 then coreRV64ComputeMerkleRootBase + 84#64
  else coreRV64ComputeMerkleRootBase + 284#64

/-- The branch on the parity. -/
theorem leads_parity {pc one two : Word} {post : State → Prop} {k : Nat}
    (even : k % 2 = 0 → Leads p lib ⟨one, u, heap⟩ post)
    (odd : k % 2 = 1 → Leads p lib ⟨two, u, heap⟩ post)
    (at_ : pc = if BitVec.ofNat 64 k &&& 1#64 = 0#64 then one else two) :
    Leads p lib ⟨pc, u, heap⟩ post := by
  subst at_
  rw [parity_word]
  rcases Nat.mod_two_eq_zero_or_one k with is | is <;> rw [is]
  · exact even is
  · exact odd is

set_option maxRecDepth 65536 in
/-- The start of a round. It then goes on by the parity of the number of
hashes. -/
theorem leads_scan (cover : lib.Covers (compareLibrary p)) (site : RootSite p H v b n cap r m)
    (some : 1 < xs.length) (saved : RootSaved p lib cell r heap)
    (level : Level p H v b n cap r m c size xs heap) (regs : RootRegs cell v c f r u)
    (u9 : u 9 = BitVec.ofNat 64 xs.length) (u26 : u 26 = c + BitVec.ofNat 64 (32 * xs.length)) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 76#64, u, heap⟩
      (Reached (parted xs) fun u heap =>
        RootSaved p lib cell r heap ∧ Level p H v b n cap r m c size xs heap ∧
        RootRegs cell v c (scanned (r 12) f xs) r u ∧
        u 26 = c + BitVec.ofNat 64 (32 * xs.length)) := by
  have code' := saved.code .computeMerkleRoot
  have regs' := regs
  obtain ⟨u2, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs'
  have wrap := level.row.wrap
  have fit := level.row.fit
  have limit : 32 * xs.length < 2 ^ 63 := (Nat.lt_of_le_of_lt level.short (by decide))
  rv_run code' 80 84 284
  refine leads_branch (fun null => ?_) fun place => ?_
  · rw [show scanned (r 12) f xs = f from ite_eq_left null]
    rv_run code' 84 284
    refine leads_parity (fun even => ?_) (fun odd => ?_) rfl
    · refine .done ⟨(ite_eq_left even).symm, saved, level, ?_, by rv_fact⟩
      constructor <;> (try dsimp only) <;> rv_fact
    · refine .done ⟨(ite_eq_right (by omega)).symm, saved, level, ?_, by rv_fact⟩
      constructor <;> (try dsimp only) <;> rv_fact
  · rw [show scanned (r 12) f xs = (f || levelMutation xs) from ite_eq_right place]
    rv_run code' 80
    rw [toNat_small (by omega)]
    refine leads_branch (fun few => absurd few (by omega)) fun _ => ?_
    rv_run code' 250
    rw [pairs_word some limit]
    refine (scanLoop (f := f) (i := 0) (j := xs.length / 2 - 1) cover site (by omega)
      ⟨saved, level, ⟨f, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩).bind ?_
    · constructor <;> rv_fact
    · rv_fact
    · rv_fact
    · rw [Nat.mul_zero, BitVec.add_zero]
      rv_fact
    · rv_fact
    rintro ⟨_, u, heap⟩ ⟨pc, saved, level, regs, u9, u26⟩
    dsimp only at pc saved level regs u9 u26
    subst pc
    have code' := saved.code .computeMerkleRoot
    obtain ⟨u2, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs
    rv_run code' 84 284
    refine leads_parity (fun even => ?_) (fun odd => ?_) rfl
    · refine .done ⟨(ite_eq_left even).symm, saved, level, ?_, by rv_fact⟩
      constructor <;> (try dsimp only) <;> rv_fact
    · refine .done ⟨(ite_eq_right (by omega)).symm, saved, level, ?_, by rv_fact⟩
      constructor <;> (try dsimp only) <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
