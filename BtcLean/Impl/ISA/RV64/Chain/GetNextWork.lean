import BtcLean.Impl.ISA.RV64.Chain.CalculateNextWork

/-!
  # The required target in Core on RV64

  `GetNextWorkRequired` decides which target the next header must carry. It
  computes a new target after each period. In between it repeats the last
  target, or on a test network it walks back to the last target that is not the
  easiest one.

  Checked claims:
  * `leads_getNextWork`: the function returns the target of
    `PowParams.getNextWorkRequired`. The two assertions in the function never
    fail, because the branch reaches down to the genesis block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (PowParams)
open BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {u : Nat → Word} {heap : Memory} {params : PowParams} {last : BlockHeader} {rest : Branch}
  {newTime : UInt32}

/-- What the function saved and the registers that it keeps. -/
private structure Frame (cell : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  u2 : u 2 = r 2 - 96#64
  u19 : u 19 = cell
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  sg : readLE heap (r 2 - 56#64) 8 = readLE m cell 8
  changes : Changes [(r 2 - 4672#64, 4672)] m heap

/-- The function returns the target that a computation gave. -/
private abbrev Gives (r : Nat → Word) (m : Memory) (target : Option UInt32) : State → Prop :=
  Returned ⟨coreRV64GetNextWorkBase, r, m⟩ [(r 2 - 4672#64, 4672)] fun q _ =>
    ∃ bits, target = some bits ∧ q 10 = bits.toBitVec.signExtend 64

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish {target : Option UInt32} {bits : UInt32} (host : Host p lib cell m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4672#64, 4672))
    (code : Linked p CoreHeaderRV64.image heap) (value : target = some bits)
    (frame : Frame cell r m u heap) (u10 : u 10 = bits.toBitVec.signExtend 64) :
    Leads p lib ⟨coreRV64GetNextWorkBase + 138#64, u, heap⟩ (Gives r m target) := by
  obtain ⟨u2, u19, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have code' := code .getNextWork
  rv_run code'
  rv_run code'
  rv_return
  exact ⟨bits, value, rfl⟩

/-- The walk ends at the start of a period or at another target. -/
private theorem walk_stops {height : Nat} {older : List BlockHeader}
    (stop : height % params.interval = 0 ∨ last.bits ≠ params.powLimitCompact) :
    params.minDifficultyWalk height last older = some last.bits := by
  have : ¬(height % params.interval ≠ 0 ∧ last.bits = params.powLimitCompact) := by tauto
  cases older <;> rw [PowParams.minDifficultyWalk, ite_eq_right this]

set_option maxRecDepth 65536 in
/-- The tests of one round of the walk. -/
private theorem round {f : Word × BlockHeader} (host : Host p lib cell m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4672#64, 4672))
    (code : Linked p CoreHeaderRV64.image heap) (small : params.interval < 2 ^ 63)
    (chain : BranchAt p ((u 15, last) :: f :: rest) m) (frame : Frame cell r m u heap)
    (u10 : u 10 = last.bits.toBitVec.signExtend 64)
    (u13 : u 13 = params.powLimitCompact.toBitVec.signExtend 64)
    (u14 : u 14 = BitVec.ofNat 64 params.interval)
    (more : ∀ v, Frame cell r m v heap → v 8 = u 8 →
      v 13 = params.powLimitCompact.toBitVec.signExtend 64 →
      v 14 = BitVec.ofNat 64 params.interval →
      Leads p lib ⟨coreRV64GetNextWorkBase + 212#64, v, heap⟩
        (Gives r m (params.minDifficultyWalk rest.length f.2 rest.headers))) :
    Leads p lib ⟨coreRV64GetNextWorkBase + 200#64, u, heap⟩
      (Gives r m (params.minDifficultyWalk (rest.length + 1) last
        (f.2 :: rest.headers))) := by
  have frame' := frame
  obtain ⟨u2, u19, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have ⟨shown, fixed⟩ := chain.1.links
  have height := chain.1.height
  have low := chain.1.small
  rw [List.length_cons] at height low
  have code' := code .getNextWork
  rv_run code' 138
  rw [narrow_ofNat, signed_small low, remainder_small64 (by omega) small]
  have less := Nat.mod_le (rest.length + 1) params.interval
  refine leads_branch (fun stop => ?_) fun go => ?_
  · have stop : (rest.length + 1) % params.interval = 0 :=
      (ofNat_same (by omega) (by decide)).mp stop
    refine finish host link stack code (walk_stops (.inl stop)) ?_ (by rv_fact)
    constructor <;> rv_fact
  · have go : (rest.length + 1) % params.interval ≠ 0 := fun eq => go (by rw [eq])
    rv_run code' 138
    simp only [signed_same]
    refine leads_branch (fun same => ?_) fun other => ?_
    · have same : last.bits = params.powLimitCompact := UInt32.toBitVec_inj.mp same.symm
      rw [PowParams.minDifficultyWalk, ite_eq_left ⟨go, same⟩]
      refine more _ ?_ (show put u 15 _ 8 = u 8 from by rv_fact) (by rv_fact) (by rv_fact)
      constructor <;> rv_fact
    · refine finish host link stack code (walk_stops (.inr fun eq => other (by rw [eq]))) ?_
        (by rv_fact)
      constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The walk to an older target. -/
private theorem walk {f : Word × BlockHeader} (host : Host p lib cell m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4672#64, 4672))
    (code : Linked p CoreHeaderRV64.image heap) (small : params.interval < 2 ^ 63)
    (chain : BranchAt p ((u 15, last) :: f :: rest) m) (frame : Frame cell r m u heap)
    (u8 : u 8 = f.1) (u10 : u 10 = last.bits.toBitVec.signExtend 64)
    (u13 : u 13 = params.powLimitCompact.toBitVec.signExtend 64)
    (u14 : u 14 = BitVec.ofNat 64 params.interval) :
    Leads p lib ⟨coreRV64GetNextWorkBase + 200#64, u, heap⟩
      (Gives r m (params.minDifficultyWalk (rest.length + 1) last
        (f.2 :: rest.headers))) := by
  induction rest generalizing u last f with
  | nil =>
    refine round host link stack code small chain frame u10 u13 u14 fun v now v8 v13 v14 => ?_
    rw [u8] at v8
    clear frame u8 u10 u13 u14
    obtain ⟨v2, v19, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := now
    have ⟨shown, fixed⟩ := chain.2.1.links
    have ⟨shown', fixed'⟩ := chain.2.1.fields
    have previous := chain.2.1.previous
    have bits := chain.2.1.bits
    have code' := code .getNextWork
    rv_run code' 138 200
    rv_run code' 138
    refine finish host link stack code (walk_stops (params := params) (last := f.2)
      (older := []) (.inl (Nat.zero_mod _))) ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
  | cons g rest ih =>
    refine round host link stack code small chain frame u10 u13 u14 fun v now v8 v13 v14 => ?_
    rw [u8] at v8
    clear frame u8 u10 u13 u14
    obtain ⟨v2, v19, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := now
    have ⟨shown, fixed⟩ := chain.2.1.links
    have ⟨shown', fixed'⟩ := chain.2.1.fields
    have previous := chain.2.1.previous
    have bits := chain.2.1.bits
    have live := host.live (a := g.1) (by have := chain.2.2.1.links.shown; region)
    have code' := code .getNextWork
    rv_run code' 138 200
    refine leads_branch (fun none => absurd none live) fun _ => ?_
    refine ih chain.2 ?_ (by rv_fact; rfl) (by rv_fact) (by rv_fact) (by rv_fact)
    constructor <;> rv_fact

/-- The comparison of the new time with two spacings after the last block. -/
private theorem late_iff {gap : Nat} (small : gap < 2 ^ 60) (x y : UInt32) :
    (BitVec.ofNat 64 gap <<< 1 + x.toBitVec.setWidth 64).toInt < (y.toBitVec.setWidth 64).toInt ↔
      x.toNat + gap * 2 < y.toNat := by
  have := x.toNat_lt
  have := y.toNat_lt
  have wide (z : UInt32) : z.toBitVec.setWidth 64 = BitVec.ofNat 64 z.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, UInt32.toNat_toBitVec, BitVec.toNat_ofNat])
  rw [shift_left, wide, wide, ← BitVec.ofNat_add,
    toInt_small (by omega), toInt_small (by omega)]
  omega

set_option maxRecDepth 65536 in
/-- Inside a period the target stays, or the function walks back. -/
private theorem between (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4672#64, 4672))
    (table : PowParamsAt p (r 12) params m) (chain : BranchAt p ((r 10, last) :: rest) m)
    (header : Shown p.readable 4 (r 11 + 68#64, 4))
    (gap : Apart (r 2 - 4672#64, 4672) (r 11 + 68#64, 4))
    (time : readLE m (r 11 + 68#64) 4 = newTime.toBitVec.setWidth 64)
    (code : Linked p CoreHeaderRV64.image heap)
    (inside : (rest.length + 1) % params.interval ≠ 0) (frame : Frame cell r m u heap)
    (u8 : u 8 = r 10) (u9 : u 9 = r 12) (u20 : u 20 = r 11)
    (u11 : u 11 = BitVec.ofNat 64 params.targetSpacing)
    (u13 : u 13 = params.powLimitCompact.toBitVec.signExtend 64)
    (u14 : u 14 = BitVec.ofNat 64 params.interval) :
    Leads p lib ⟨coreRV64GetNextWorkBase + 166#64, u, heap⟩ (Gives r m
      (params.getNextWorkRequired rest.length (last :: rest.headers) newTime)) := by
  have frame' := frame
  obtain ⟨u2, u19, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have minimum := table.minimum
  have small : params.interval < 2 ^ 63 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans table.small (by decide))
  have ⟨shown, fixed⟩ := table.fields
  have ⟨shown', fixed'⟩ := chain.1.links
  have ⟨shown'', fixed''⟩ := chain.1.fields
  have height := chain.1.height
  have bits := chain.1.bits
  have before := chain.1.time
  have previous := chain.1.previous
  have code' := code .getNextWork
  rv_run code'
  simp only [flag_zero]
  refine leads_branch (fun off => ?_) fun on => ?_
  · rv_run code' 138
    refine finish host link stack code
      (PowParams.getNextWorkRequired_of_not_boundary _ off inside _ _ _) ?_ (by rv_fact)
    constructor <;> rv_fact
  · have on' := Bool.eq_true_of_not_eq_false on
    rv_run code' 138
    simp only [late_iff (show params.targetSpacing < 2 ^ 60 from
      lt_of_le_of_lt table.whole table.small)]
    refine leads_branch (fun late => ?_) fun early => ?_
    · refine finish host link stack code (bits := params.powLimitCompact) ?_ ?_ (by rv_fact)
      · rw [PowParams.getNextWorkRequired, ite_eq_left inside, ite_eq_left on', ite_eq_left late]
      · constructor <;> rv_fact
    · rw [PowParams.getNextWorkRequired, ite_eq_left inside, ite_eq_left on', ite_eq_right early]
      cases rest with
      | nil =>
        rv_run code' 138 200
        refine finish host link stack code (walk_stops (params := params) (last := last)
          (older := []) (.inl (Nat.zero_mod _))) ?_ ?_
        · constructor <;> rv_fact
        · rv_fact
      | cons f rest =>
        have live := host.live (a := f.1) (by have := chain.2.1.links.shown; region)
        rv_run code' 138 200
        refine leads_branch (fun none => absurd none live) fun _ => ?_
        refine walk host link stack code small chain ?_ ?_ ?_ ?_ ?_
        · constructor <;> rv_fact
        · rv_fact
          rfl
        all_goals rv_fact

set_option maxRecDepth 65536 in
/-- After a period the target follows from the time that the period took. -/
private theorem boundary (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4672#64, 4672))
    (table : PowParamsAt p (r 12) params m) (chain : BranchAt p ((r 10, last) :: rest) m)
    (code : Linked p CoreHeaderRV64.image heap) (uint : Linked p CoreUintRV64.image heap)
    (table' : PowParamsAt p (r 12) params heap) (chain' : BranchAt p ((r 10, last) :: rest) heap)
    (edge : (rest.length + 1) % params.interval = 0) (frame : Frame cell r m u heap)
    (u8 : u 8 = r 10) (u9 : u 9 = r 12) (u14 : u 14 = BitVec.ofNat 64 params.interval)
    (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetNextWorkBase + 96#64, u, heap⟩ (Gives r m
      (params.getNextWorkRequired rest.length (last :: rest.headers) newTime)) := by
  have frame' := frame
  obtain ⟨u2, u19, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have still := table.still
  have lead : 0 < params.interval := Nat.div_pos table.whole table.positive
  have period : params.interval ≤ rest.length + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero edge)
  have ⟨shown, fixed⟩ := table.fields
  have ⟨shown'', fixed''⟩ := chain.1.fields
  have bits := chain.1.bits
  have small := chain.1.small
  have wrap : ((((BitVec.ofNat 64 rest.length - BitVec.ofNat 64 params.interval).setWidth
      32).signExtend 64 + 1#64).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (rest.length + 1 - params.interval) := by
    have := back_steps lead period small
    rwa [narrow_ofNat, signed_small small] at this
  have code' := code .getNextWork
  rv_run code'
  rw [wrap, toInt_small (by omega)]
  refine leads_branch (fun low => absurd low (by omega)) fun _ => ?_
  rv_run code'
  obtain ⟨first, start⟩ : ∃ first, (last :: rest.headers)[params.interval - 1]? = some first :=
    ⟨_, List.getElem?_eq_getElem (by rw [List.length_cons, Branch.headers, List.length_map]; omega)⟩
  have rule : params.getNextWorkRequired rest.length (last :: rest.headers) newTime =
      some (params.calculateNextWorkRequired last first) := by
    rw [PowParams.getNextWorkRequired_of_boundary _ edge, start]
    rfl
  obtain ⟨a, older, below⟩ := first_entry (w := r 10) lead period start
  have lower : rest.length + 1 - params.interval < ((r 10, last) :: rest).length := by
    rw [List.length_cons]
    omega
  have start' := host
  have host : Host p lib cell heap :=
    ⟨slot, slotFixed, by rv_fact, guard, guardFixed, keep, cover, null⟩
  rv_call leads_getAncestor host code (es := (r 10, last) :: rest)
    (tip := Eq.trans (by rv_fact) (show r 10 = Branch.tip ((r 10, last) :: rest) from rfl))
    with q next changes' found
  rw [below, show Branch.tip ((a, first) :: older) = a from rfl] at found
  have entry := chain.below (rest.length + 1 - params.interval)
  rw [below] at entry
  have ⟨shownFirst, fixedFirst⟩ := entry.1.fields
  have time := entry.1.time
  have live := host.live (a := a) (by have := entry.1.links.shown; region)
  have code' := code .getNextWork
  rv_run code'
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  rv_run code'
  simp only [flag_zero]
  refine leads_branch (fun on => ?_) fun off => ?_
  · rv_run code'
    rv_call leads_calculateNextWorkBody host code uint (last := last) (first := first)
      (rest := rest) with q out changes'' result
    have code' := code .getNextWork
    rv_run code' 138
    refine finish start' link stack code rule ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
      rw [PowParams.calculateNextWorkRequired, on]
      rfl
  · rv_run code' 138
    refine finish start' link stack code rule ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
      rw [PowParams.calculateNextWorkRequired, Bool.eq_true_of_not_eq_false off]
      rfl

set_option maxRecDepth 65536 in
/-- `GetNextWorkRequired` returns the target that the next header must carry. -/
theorem leads_getNextWork (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (uint : Linked p CoreUintRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4672#64, 4672))
    (table : PowParamsAt p (r 12) params m) (chain : BranchAt p ((r 10, last) :: rest) m)
    (small : rest.length + 1 < 2 ^ 31) (header : Shown p.readable 4 (r 11 + 68#64, 4))
    (gap : Apart (r 2 - 4672#64, 4672) (r 11 + 68#64, 4))
    (time : readLE m (r 11 + 68#64) 4 = newTime.toBitVec.setWidth 64) :
    Leads p lib ⟨coreRV64GetNextWorkBase, r, m⟩
      (Returned ⟨coreRV64GetNextWorkBase, r, m⟩ [(r 2 - 4672#64, 4672)] fun q _ =>
        ∃ bits, params.getNextWorkRequired rest.length (last :: rest.headers) newTime =
          some bits ∧ q 10 = bits.toBitVec.signExtend 64) := by
  have boundary := fun u heap => boundary (u := u) (heap := heap) (newTime := newTime)
    host link stack table chain
  have between := fun u heap => between (u := u) (heap := heap) host link stack table chain
    header gap time
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have spacing := table.spacing
  have timespan := table.timespan
  have positive := table.positive
  have fits := table.small
  have less : params.interval ≤ params.targetTimespan := Nat.div_le_self _ _
  have within : params.targetSpacing ≤ params.targetTimespan := table.whole
  have ⟨shown, fixed⟩ := table.fields
  have ⟨shown', fixed'⟩ := chain.1.links
  have height := chain.1.height
  have live := host.live (a := r 10) (by region)
  have code' := code .getNextWork
  rv_run code'
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  rv_run code'
  have limit := table.limit
  rv_call leads_uintToArith host uint with q next changes ⟨result, value⟩
  have code' := code .getNextWork
  rv_run code'
  rv_call leads_getCompact host uint (neg := false) with q heap changes' result
  rw [value, limit] at result
  have code' := code .getNextWork
  rv_run code'
  rw [quotient_small64 (by omega) (by omega) positive,
    show params.targetTimespan / params.targetSpacing = params.interval from rfl,
    narrow_ofNat, signed_small (by omega), count_up small,
    remainder_small64 (by omega) (by omega)]
  have tiny := Nat.mod_le (rest.length + 1) params.interval
  refine leads_branch (fun edge => ?_) fun inside => ?_
  · refine boundary _ _ code uint table chain ((ofNat_same (by omega) (by decide)).mp edge)
      ?_ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact
  · refine between _ _ code (fun eq => inside (by rw [eq])) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact
    rfl

end BtcLean.Impl.ISA.RV64.Chain
