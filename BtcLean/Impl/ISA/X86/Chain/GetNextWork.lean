import BtcLean.Impl.ISA.X86.Chain.CalculateNextWork

/-!
  # The required target in Core on x86-64

  `GetNextWorkRequired` decides which target the next header must carry. It
  computes a new target after each period. In between it repeats the last
  target, or on a test network it walks back to the last target that is not the
  easiest one.

  Checked claims:
  * `leads_getNextWork`: the function returns the target of
    `PowParams.getNextWorkRequired`. The two assertions in the function never
    fail, because the branch reaches down to the genesis block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt PowParamsAt flag first_entry walk_stops
  late_iff)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (PowParams)
open BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {u : Nat → Word} {g : Flags} {heap : Memory} {params : PowParams} {last : BlockHeader}
  {rest : Branch} {newTime : UInt32}

/-- What the function saved and the registers that it keeps. -/
private structure Frame (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  u4 : u 4 = r 4 - 88#64
  kept : Keeps [14, 15] u r
  forward : Forward u
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  sg : readLE heap (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 504#64, 504)] m heap

/-- The function returns the target that a computation gave. -/
private abbrev Gives (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (target : Option UInt32) : State → Prop :=
  Returned saved ⟨coreAMD64GetNextWorkBase, r, f, m, fs⟩ [(r 4 - 504#64, 504)] fun q _ =>
    ∃ bits, target = some bits ∧ q 0 = bits.toBitVec.setWidth 64

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish {target : Option UInt32} {bits : UInt32} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 504#64, 504)) (top : Shown (reads p) 8 (r 4, 8))
    (code : Linked p CoreHeaderAMD64.image heap) (value : target = some bits)
    (frame : Frame fs r m u heap) (u6 : u 6 = bits.toBitVec.setWidth 64) :
    Leads p lib ⟨coreAMD64GetNextWorkBase + 178#64, u, g, heap, fs⟩ (Gives r f m fs target) := by
  obtain ⟨u4, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getNextWork
  x_run code'
  x_run code'
  x_return
  exact ⟨bits, value, rfl⟩

set_option maxRecDepth 65536 in
/-- The walk to an older target. -/
private theorem walk {e : Word × BlockHeader} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 504#64, 504)) (top : Shown (reads p) 8 (r 4, 8))
    (code : Linked p CoreHeaderAMD64.image heap) (small : params.interval < 2 ^ 63)
    (lead : 0 < params.interval) (chain : BranchAt (user p) (e :: rest) m)
    (frame : Frame fs r m u heap) (u1 : u 1 = BitVec.ofNat 64 params.interval) (u3 : u 3 = e.1)
    (u7 : u 7 = params.powLimitCompact.toBitVec.setWidth 64) :
    Leads p lib ⟨coreAMD64GetNextWorkBase + 266#64, u, g, heap, fs⟩
      (Gives r f m fs (params.minDifficultyWalk rest.length e.2 rest.headers)) := by
  induction rest generalizing u e g with
  | nil =>
    obtain ⟨u4, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
    obtain ⟨shown, fixed⟩ := chain.1.links.user
    obtain ⟨shown', fixed'⟩ := chain.1.fields.user
    have previous := chain.1.previous
    have bits := chain.1.bits
    have code' := code .getNextWork
    x_run code' 178 248
    x_run code' 178
    refine finish host link stack top code (walk_stops (.inl (Nat.zero_mod _))) ?_ (by x_fact)
    constructor <;> x_fact
  | cons b rest ih =>
    obtain ⟨u4, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
    obtain ⟨shown, fixed⟩ := chain.1.links.user
    obtain ⟨shown', fixed'⟩ := chain.1.fields.user
    have previous := chain.1.previous
    have bits := chain.1.bits
    have height := chain.1.height
    have low := chain.1.small
    rw [List.length_cons] at height low
    have live := host.live (a := b.1) (by have := chain.2.1.links.user.1; region)
    have ⟨divisor, _⟩ := division_some small lead
    have remainder : (((BitVec.ofNat 64 (rest.length + 1)).setWidth 32).signExtend 64).srem
        (BitVec.ofNat 64 params.interval) =
          BitVec.ofNat 64 ((rest.length + 1) % params.interval) := by
      rw [narrow_ofNat, signed_small low]
      exact srem_small (by omega) small
    have code' := code .getNextWork
    x_run code' 178 248
    refine leads_branch (fun none => absurd none live) fun _ => ?_
    x_run code' 178 266
    rw [remainder]
    have less := Nat.mod_le (rest.length + 1) params.interval
    refine leads_branch (fun stop => ?_) fun go => ?_
    · have stop : (rest.length + 1) % params.interval = 0 :=
        (ofNat_same (by omega) (by decide)).mp stop
      refine finish host link stack top code (walk_stops (.inl stop)) ?_ (by x_fact)
      constructor <;> x_fact
    · have go : (rest.length + 1) % params.interval ≠ 0 := fun eq => go (by rw [eq])
      x_run code' 178 266
      refine leads_branch (fun same => ?_) fun other => ?_
      · have same : e.2.bits = params.powLimitCompact := UInt32.toBitVec_inj.mp same.symm
        rw [List.length_cons, Branch.headers, List.map_cons, PowParams.minDifficultyWalk,
          ite_eq_left ⟨go, same⟩]
        refine ih chain.2 ?_ (by x_fact) (by x_fact; rfl) (by x_fact)
        constructor <;> x_fact
      · refine finish host link stack top code (walk_stops (.inr fun eq => other (by rw [eq]))) ?_
          (by x_fact)
        constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- Inside a period the target stays, or the function walks back. -/
private theorem between (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 504#64, 504)) (top : Shown (reads p) 8 (r 4, 8))
    (table : PowParamsAt (user p) (r 2) params m)
    (chain : BranchAt (user p) ((r 7, last) :: rest) m)
    (header : Shown (reads p) 4 (r 6 + 68#64, 4)) (gap : Apart (r 4 - 504#64, 504) (r 6 + 68#64, 4))
    (time : readLE m (r 6 + 68#64) 4 = newTime.toBitVec.setWidth 64)
    (code : Linked p CoreHeaderAMD64.image heap)
    (inside : (rest.length + 1) % params.interval ≠ 0) (frame : Frame fs r m u heap)
    (u1 : u 1 = BitVec.ofNat 64 params.interval) (u3 : u 3 = r 7) (u5 : u 5 = r 2)
    (u7 : u 7 = params.powLimitCompact.toBitVec.setWidth 64)
    (u8 : u 8 = BitVec.ofNat 64 params.targetSpacing) (u12 : u 12 = r 6) :
    Leads p lib ⟨coreAMD64GetNextWorkBase + 208#64, u, g, heap, fs⟩ (Gives r f m fs
      (params.getNextWorkRequired rest.length (last :: rest.headers) newTime)) := by
  have small : params.interval < 2 ^ 63 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans table.small (by decide))
  have lead : 0 < params.interval := Nat.div_pos table.whole table.positive
  have minimum := table.minimum
  obtain ⟨u4, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  obtain ⟨shown, fixed⟩ := table.fields.user
  obtain ⟨shown', fixed'⟩ := chain.1.fields.user
  have before := chain.1.time
  have bits := chain.1.bits
  have code' := code .getNextWork
  x_run code' 288
  simp only [flag_test]
  refine leads_branch (fun off => ?_) fun on => ?_
  · x_run code' 178
    refine finish host link stack top code
      (PowParams.getNextWorkRequired_of_not_boundary _ off inside _ _ _) ?_ (by x_fact)
    constructor <;> x_fact
  · have on' := Bool.eq_true_of_not_eq_false on
    x_run code' 178 266
    simp only [BitVec.add_comm (last.time.toBitVec.setWidth 64), late_iff
      (show params.targetSpacing < 2 ^ 60 from lt_of_le_of_lt table.whole table.small)]
    refine leads_branch (fun late => ?_) fun early => ?_
    · refine finish host link stack top code (bits := params.powLimitCompact) ?_ ?_ (by x_fact)
      · rw [PowParams.getNextWorkRequired, ite_eq_left inside, ite_eq_left on', ite_eq_left late]
      · constructor <;> x_fact
    · rw [PowParams.getNextWorkRequired, ite_eq_left inside, ite_eq_left on', ite_eq_right early]
      x_run code' 266
      refine walk host link stack top code small lead chain ?_ ?_ ?_ ?_
      · constructor <;> x_fact
      all_goals x_fact

set_option maxRecDepth 65536 in
/-- After a period the target follows from the time that the period took. -/
private theorem boundary (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 504#64, 504)) (top : Shown (reads p) 8 (r 4, 8))
    (table : PowParamsAt (user p) (r 2) params m)
    (chain : BranchAt (user p) ((r 7, last) :: rest) m)
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones heap)
    (table' : PowParamsAt (user p) (r 2) params heap)
    (chain' : BranchAt (user p) ((r 7, last) :: rest) heap)
    (edge : (rest.length + 1) % params.interval = 0) (frame : Frame fs r m u heap)
    (u1 : u 1 = BitVec.ofNat 64 params.interval) (u3 : u 3 = r 7) (u5 : u 5 = r 2)
    (u6 : u 6 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreAMD64GetNextWorkBase + 118#64, u, g, heap, fs⟩ (Gives r f m fs
      (params.getNextWorkRequired rest.length (last :: rest.headers) newTime)) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u4, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  have still := table.still
  have lead : 0 < params.interval := Nat.div_pos table.whole table.positive
  have period : params.interval ≤ rest.length + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero edge)
  obtain ⟨shown, fixed⟩ := table.fields.user
  obtain ⟨shown', fixed'⟩ := chain.1.fields.user
  have bits := chain.1.bits
  have small := chain.1.small
  obtain ⟨first, start⟩ : ∃ first, (last :: rest.headers)[params.interval - 1]? = some first :=
    ⟨_, List.getElem?_eq_getElem (by rw [List.length_cons, Branch.headers, List.length_map]; omega)⟩
  have rule : params.getNextWorkRequired rest.length (last :: rest.headers) newTime =
      some (params.calculateNextWorkRequired last first) := by
    rw [PowParams.getNextWorkRequired_of_boundary _ edge, start]
    rfl
  obtain ⟨a, older, below⟩ := first_entry (w := r 7) lead period start
  have lower : rest.length + 1 - params.interval < ((r 7, last) :: rest).length := by
    rw [List.length_cons]
    omega
  have entry := chain.below (rest.length + 1 - params.interval)
  rw [below] at entry
  obtain ⟨shown₁, fixed₁⟩ := entry.1.fields.user
  have first_time := entry.1.time
  have live := host.live (a := a) (by have := entry.1.links.user.1; region)
  have code' := code .getNextWork
  x_run code'
  rw [back_small period, toInt_small32 (by omega)]
  refine leads_branch (fun low => absurd low (by omega)) fun _ => ?_
  x_run code'
  x_call leads_getAncestor host code (es := (r 7, last) :: rest)
    (h := rest.length + 1 - params.interval)
    (tip := Eq.trans (by x_fact) (show r 7 = Branch.tip ((r 7, last) :: rest) from rfl))
    with q next changes' found
  rw [below, show Branch.tip ((a, first) :: older) = a from rfl] at found
  have code' := code .getNextWork
  x_run code'
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  x_run code' 288
  simp only [flag_test]
  refine leads_branch (fun on => ?_) fun off => ?_
  · x_run code'
    x_call leads_calculateNextWorkBody host code uint ones (last := last) (first := first)
      (rest := rest) with q out changes'' result
    have code' := code .getNextWork
    x_run code' 178
    refine finish host link stack top code rule ?_ ?_
    · constructor <;> x_fact
    · x_fact
      rw [PowParams.calculateNextWorkRequired, on]
      rfl
  · x_run code' 178
    refine finish host link stack top code rule ?_ ?_
    · constructor <;> x_fact
    · x_fact
      rw [PowParams.calculateNextWorkRequired, Bool.eq_true_of_not_eq_false off]
      rfl

/-- The place of the next block inside its period. -/
private theorem position {a n : Nat} (small : a + 1 < 2 ^ 31) (fits : n < 2 ^ 63) :
    (((((BitVec.ofNat 64 a).setWidth 32).setWidth 64 + 1#64).setWidth 32).signExtend 64).srem
      (BitVec.ofNat 64 n) = BitVec.ofNat 64 ((a + 1) % n) := by
  rw [narrow_ofNat, wide_small (by omega), ← BitVec.ofNat_add, narrow_ofNat, signed_small small]
  exact srem_small (by omega) fits

set_option maxRecDepth 65536 in
/-- The remainder of the next height says if a period ends. -/
private theorem choose (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 504#64, 504)) (top : Shown (reads p) 8 (r 4, 8))
    (table : PowParamsAt (user p) (r 2) params m)
    (chain : BranchAt (user p) ((r 7, last) :: rest) m)
    (header : Shown (reads p) 4 (r 6 + 68#64, 4)) (gap : Apart (r 4 - 504#64, 504) (r 6 + 68#64, 4))
    (time : readLE m (r 6 + 68#64) 4 = newTime.toBitVec.setWidth 64)
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones heap)
    (table' : PowParamsAt (user p) (r 2) params heap)
    (chain' : BranchAt (user p) ((r 7, last) :: rest) heap) (small : rest.length + 1 < 2 ^ 31)
    (frame : Frame fs r m u heap) (u3 : u 3 = r 7) (u5 : u 5 = r 2) (u12 : u 12 = r 6)
    (u0 : u 0 = params.powLimitCompact.toBitVec.setWidth 64) :
    Leads p lib ⟨coreAMD64GetNextWorkBase + 76#64, u, g, heap, fs⟩ (Gives r f m fs
      (params.getNextWorkRequired rest.length (last :: rest.headers) newTime)) := by
  obtain ⟨u4, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨fields, _, _, _, _, spacing, timespan, positive, whole, fits⟩ := table
  obtain ⟨shown, fixed⟩ := fields.user
  obtain ⟨shown', fixed'⟩ := chain.1.links.user
  have height := chain.1.height
  have less : params.interval ≤ params.targetTimespan := Nat.div_le_self _ _
  have within : params.targetSpacing ≤ params.targetTimespan := whole
  have quotient : (BitVec.ofNat 64 params.targetTimespan).sdiv (BitVec.ofNat 64
      params.targetSpacing) = BitVec.ofNat 64 params.interval := sdiv_small (by omega) (by omega)
  have ⟨spacingSome, spacingExact⟩ := division_some (b := params.targetSpacing) (by omega) positive
  have ⟨leadSome, leadExact⟩ := division_some (b := params.interval) (by omega)
    (Nat.div_pos whole positive)
  have remainder := position (small := small) (n := params.interval) (by omega)
  have less := Nat.mod_le (rest.length + 1) params.interval
  have code' := code .getNextWork
  x_run code' 118 208
  rotate_left
  · exact .inr (by simpa only [quotient] using leadExact)
  · simpa only [quotient] using leadSome
  simp only [quotient, remainder]
  have framed : ∀ v : Nat → Word, v 4 = r 4 - 88#64 → Keeps [14, 15] v r → Forward v →
      Frame fs r m v heap := fun v v4 kept df => ⟨v4, kept, df, s13, s12, s5, s3, sg, changes⟩
  refine leads_branch (fun edge => ?_) fun inside => ?_
  · refine boundary host link stack top table chain code uint ones table' chain'
      ((ofNat_same (by omega) (by decide)).mp edge) (framed _ ?_ ?_ ?_) ?_ ?_ ?_ ?_
    all_goals x_fact
    rw [narrow_ofNat, wide_small (by omega)]
  · refine between host link stack top table chain header gap time code
      (fun eq => inside (by rw [eq])) (framed _ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- `GetNextWorkRequired` returns the target that the next header must carry. -/
theorem leads_getNextWork (host : Host p lib fs) (code : Linked p CoreHeaderAMD64.image m)
    (uint : Linked p CoreUintAMD64.image m) (ones : Constant p coreAMD64OnesBase coreAMD64Ones m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 504#64, 504)) (top : Shown (reads p) 8 (r 4, 8))
    (table : PowParamsAt (user p) (r 2) params m)
    (chain : BranchAt (user p) ((r 7, last) :: rest) m)
    (small : rest.length + 1 < 2 ^ 31) (header : Shown (reads p) 4 (r 6 + 68#64, 4))
    (gap : Apart (r 4 - 504#64, 504) (r 6 + 68#64, 4))
    (time : readLE m (r 6 + 68#64) 4 = newTime.toBitVec.setWidth 64) :
    Leads p lib ⟨coreAMD64GetNextWorkBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64GetNextWorkBase, r, f, m, fs⟩ [(r 4 - 504#64, 504)] fun q _ =>
        ∃ bits, params.getNextWorkRequired rest.length (last :: rest.headers) newTime =
          some bits ∧ q 0 = bits.toBitVec.setWidth 64) := by
  have start := And.intro table chain
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨fields, limit, minimum, _, still, spacing, timespan, positive, whole, fits⟩ := table
  obtain ⟨shown, fixed⟩ := fields.user
  obtain ⟨shown', fixed'⟩ := chain.1.links.user
  have height := chain.1.height
  have live := host.live (a := r 7) (by region)
  have code' := code .getNextWork
  x_run code'
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  x_run code'
  x_call leads_uintToArith host uint with q next changes ⟨result, value⟩
  have code' := code .getNextWork
  x_run code'
  x_call leads_getCompact host uint (neg := false) with q heap changes' result
  refine choose host link stack top start.1 start.2 header gap time code
    uint ones (by assumption) (by assumption) small ?_ ?_ ?_ ?_ result
  · constructor <;> x_fact
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
