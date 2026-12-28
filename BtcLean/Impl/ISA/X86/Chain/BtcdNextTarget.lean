import BtcLean.Impl.ISA.RV64.Chain.SecondsWord
import BtcLean.Impl.ISA.X86.Chain.BtcdBigToCompact
import BtcLean.Impl.ISA.X86.Chain.BtcdRetargetLogs
import BtcLean.Impl.ISA.X86.Chain.SecondsWord

/-!
  # The end of btcd's difficulty adjustment on x86-64

  At the end `calcNextRequiredDifficulty` multiplies the old target with the
  duration of the period, divides by the intended duration, compares with the
  proof of work limit, and encodes the result.

  Checked claims:
  * `leads_product`: the code returns the compact form of the quotient, or of
    the limit when the quotient is above the limit.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Big Given Limbs NetworkAt NodeAt Now count_le count_ne_zero count_shift orderWord_pos
    owned_prefix shown_prefix)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m heap : Memory} {p : PowParams}
  {f g : Flags} {fs : Word}
  {t o j a w b d v e : Word} {cost len cap n len' cap' k : Nat} {z y : Int} {h : BlockHeader}

set_option maxRecDepth 65536 in
/-- The code that encodes the new target. The integer on the stack has it. -/
private theorem leads_encode (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfc67d0#64 t o j) (net : NetworkAt G.base S a p)
      (node : NodeAt G.base S v h n)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (e, 8 * cap'), (r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56),
        (r 4, 8)]
      [] (21 * G.fee + 1088) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (off : Away (r 4 + 18446744073709551256#64, 360) [(b, 32), (d, 8 * cap)])
    (obj : Shown (reads G.p) 8 (b, 32)) (words : Shown (reads G.p) 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (off' : Away (e, 8 * cap')
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8), (b, 32),
      (d, 8 * cap)])
    (words' : Owned (reads G.p) (writes G.p) 8 (e, 8 * cap'))
    (next : Big heap (r 4 + 18446744073709551544#64) e len' cap' y) (pos : 0 ≤ y) (few' : cap' ≤ 64)
    (target : readLE heap (r 4 + 18446744073709551464#64) 8 = b)
    : Leads G.p G.lib ⟨0x7b8a03#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 0) = getCompact y.toNat ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  xgo_resume 352
  xgo_run
  xgo_call leads_bigToCompact (d := e) (len := len') (cap := cap') (z := y) rt math work ints
    with q heap same
  · exact next.same (by region) (by region)
  rw [← same]
  refine leads_logHeight (m := m) (cost := cost) (len := len) (z := z) rt big work code
    context tables types ints logger net node ready ?_ ?_ spill off obj words ?_ few ?_ ?_ ?_ ?_ ?_
  · xgo_midway
  · go_state
  · exact value.same (by region) (by region)
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The code that lowers the new target to the limit of the network. -/
private theorem leads_limit (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfc67d0#64 t o j) (net : NetworkAt G.base S a p)
      (node : NodeAt G.base S v h n)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(e, 8 * cap'), (r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (e, 8 * cap'), (r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56),
        (r 4, 8)]
      [] (21 * G.fee + 1088) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (off : Away (r 4 + 18446744073709551256#64, 360) [(b, 32), (d, 8 * cap)])
    (obj : Shown (reads G.p) 8 (b, 32)) (words : Shown (reads G.p) 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (off' : Away (e, 8 * cap')
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8), (b, 32),
      (d, 8 * cap)])
    (words' : Owned (reads G.p) (writes G.p) 8 (e, 8 * cap'))
    (next : Big heap (r 4 + 18446744073709551544#64) e len' cap' y)
    (pos : 0 ≤ y) (some : 0 < p.powLimit) (few' : cap' ≤ 64)
    (target : readLE heap (r 4 + 18446744073709551464#64) 8 = b)
    : Leads G.p G.lib ⟨0x7b8865#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 0) = getCompact (if p.powLimit < y.toNat then p.powLimit else y.toNat) ∧
          q 3 = 0#64 ∧ q 1 = 0#64) := by
  have shown₂ : Shown (reads G.p) 8 (0xb14f50#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0xb14f50#64, 72) := tables.chain.constant.own
  have params : readLE S.start 0xb14f70#64 8 = 0x7cd580#64 :=
    tables.chain.constant.read 32 8 0x7cd580 (by decide)
  have shown₁ : Shown (reads G.p) _ _ := net.shown
  have field₁ := net.field
  have table := net.params
  generalize ptr : readLE S.start (a + 48#64) 8 = q at table
  have shown₃ : Shown (reads G.p) _ _ := table.shown
  have own₃ := table.own
  obtain ⟨d₁, len₁, cap₁, limit⟩ := table.limit
  generalize ptr₁ : readLE S.start (q + 104#64) 8 = c at limit
  have shown₄ : Shown (reads G.p) _ _ := limit.shown
  have own₄ := limit.own
  have words₄ : Shown (reads G.p) _ _ := limit.words
  have inner₄ := limit.inner
  have value₄ := limit.value
  replace now := (now.input own₄).input inner₄
  xgo_resume 352
  replace value₄ : Big heap c d₁ len₁ cap₁ p.powLimit := value₄.same
    (same_still (fun _ _ => rfl) still own₄) (same_still (fun _ _ => rfl) still inner₄)
  have start := limit.value.ptr
  have length := limit.value.size
  have sign := limit.value.sign
  have room := next.room
  have start' := next.ptr
  simp only [BitVec.add_assoc, addLiterals] at room start'
  rw [ite_eq_right (by omega)] at sign
  xgo_run
  xgo_run
  xgo_run
  xgo_call big.cmp _ _ _ _ _ e d₁ len' cap' len₁ cap₁ y p.powLimit with q₁ heap order
  · exact next.same (by region) (by region)
  · exact value₄.same (by region) (by region)
  replace next : Big heap (r 4 + 18446744073709551544#64) e len' cap' y :=
    next.same (by region) (by region)
  replace value₄ : Big heap c d₁ len₁ cap₁ p.powLimit := value₄.same (by region) (by region)
  replace value : Big heap b d len cap z := value.same (by region) (by region)
  have fit := next.limbs.fit
  have fit₄ := value₄.limbs.fit
  have few₄ := limit.few
  xgo_run
  refine leads_branch (fun below => ?_) fun above => ?_
  · have low : ¬p.powLimit < y.toNat := fun lt =>
      absurd ((orderWord_pos y p.powLimit).mpr (by omega)) (not_lt.mpr below)
    rw [ite_eq_right low]
    refine leads_encode (m := m) (cost := cost) (len := len) (z := z) rt big math work code
      context tables types ints logger net node ready ?_ ?_ spill off obj words
      (value.same (by region) (by region)) few ?_ ?_ ?_ ?_ off'
      words' (next.same (by region) (by region)) pos few' ?_
    · xgo_midway
    · go_state
    all_goals simp only [readMemory]
  · have high : (p.powLimit : Int) < y := (orderWord_pos y p.powLimit).mp (not_le.mp above)
    rw [ite_eq_left (by omega)]
    have fits : len₁ ≤ len' := by
      by_contra long
      have one := value₄.limbs.high (by omega)
      have two := next.limbs.lt
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (one.trans_lt
        (lt_trans (by omega) two))
      omega
    have some₁ : len₁ ≠ 0 := fun zero => by
      have := value₄.zero_iff.mp zero
      omega
    xgo_run
    xgo_run
    xgo_run
    rw [ite_eq_right (ne_of_apart (n := 32) (k := 32) (by region) (by decide) (by decide))]
    xgo_run
    rw [ite_eq_right (not_lt.mpr ((count_le (by omega) (by omega)).mpr (by omega)))]
    xgo_run
    rw [ite_eq_right (ne_of_apart (n := 8 * cap') (k := 8 * cap₁) (by region) (by omega)
      (by omega))]
    xgo_run
    rw [count_shift]
    have target₁ := owned_prefix (i := 1) (k := 8 * len₁) words' (by omega) (by decide)
    have source := shown_prefix (i := 1) (k := 8 * len₁) words₄ (by omega) (by decide)
    refine leads_have (fun heap => Limbs heap d₁ len₁ cap₁ (p.powLimit : Int).natAbs)
      (value₄.limbs.same (by region)) fun old => ?_
    xgo_call rt.memmove _ _ _ _ _ (8 * len₁) with q₂ heap copy
    have limbs : Limbs heap e len₁ cap' (p.powLimit : Int).natAbs :=
      ⟨by omega, by omega, copy.number.trans old.value, old.high⟩
    xgo_run 1603
    rw [show getCompact p.powLimit = getCompact (p.powLimit : Int).toNat by rw [Int.toNat_natCast]]
    refine leads_encode (m := m) (cost := cost) (len := len) (z := z) (len' := len₁) rt big math
      work code context tables types ints logger net node ready ?_ ?_ spill off obj words
        (value.same (by region) (by region)) few ?_ ?_ ?_ ?_ off' words' ⟨?_, ?_, ?_, ?_, limbs.same
          (by region)⟩ (by omega) few' ?_
    · xgo_midway
    · go_state
    all_goals simp only [readMemory, BitVec.add_assoc, addLiterals]
    rw [ite_eq_right (by omega)]
    rfl

set_option maxRecDepth 65536 in
/-- The code that divides by the intended duration of a period returns the bits
of the quotient, or of the proof of work limit when the quotient is above it. -/
private theorem leads_quotient (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfc67d0#64 t o j) (net : NetworkAt G.base S a p)
      (node : NodeAt G.base S v h n)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(e, 8 * cap'), (r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (e, 8 * cap'), (r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56),
        (r 4, 8)]
      [(e, 8 * cap')] (22 * G.fee + 1088) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (off : Away (r 4 + 18446744073709551256#64, 360) [(b, 32), (d, 8 * cap)])
    (obj : Shown (reads G.p) 8 (b, 32)) (words : Shown (reads G.p) 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (off' : Away (e, 8 * cap')
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8), (b, 32),
      (d, 8 * cap)])
    (words' : Owned (reads G.p) (writes G.p) 8 (e, 8 * cap'))
    (next : Big heap (r 4 + 18446744073709551544#64) e len' cap' y)
    (pos : 0 ≤ y) (some : 0 < p.powLimit) (few' : cap' ≤ 58)
    (target : readLE heap (r 4 + 18446744073709551464#64) 8 = b)
    : Leads G.p G.lib ⟨0x7b87c9#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 0) = getCompact (if p.powLimit < y.toNat / p.targetTimespan then p.powLimit
          else y.toNat / p.targetTimespan) ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  have shown₂ : Shown (reads G.p) 8 (0xb14f50#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0xb14f50#64, 72) := tables.chain.constant.own
  have params : readLE S.start 0xb14f70#64 8 = 0x7cd580#64 :=
    tables.chain.constant.read 32 8 0x7cd580 (by decide)
  have shown₁ : Shown (reads G.p) _ _ := net.shown
  have field₁ := net.field
  have table := net.params
  generalize ptr : readLE S.start (a + 48#64) 8 = q at table
  have shown₃ : Shown (reads G.p) _ _ := table.shown
  have own₃ := table.own
  have timespan := table.timespan
  have small := table.small
  xgo_resume 352
  have long : 0 < p.targetTimespan := by
    by_contra zero
    have := net.some
    rw [PowParams.interval, Nat.eq_zero_of_not_pos zero, Nat.zero_div] at this
    exact absurd this (lt_irrefl _)
  xgo_run
  xgo_run
  xgo_run
  have plus : 0 ≤ (BitVec.ofNat 64 p.targetTimespan).toInt := by
    rw [show (0 : Int) = (BitVec.ofNat 64 0).toInt from rfl, count_le (by omega) (by omega)]
    omega
  rw [seconds_high (by omega), seconds_sign (by omega), BitVec.sub_zero]
  rw [ite_eq_right (count_ne_zero (by omega) long)]
  xgo_run
  simp only [ite_eq_right (not_lt.mpr plus)] at work code context ⊢
  have fit := next.limbs.fit
  have some' : p.targetTimespan ≠ 0 := by omega
  xgo_call math.divSelf _ _ _ _ _ e (r 4 + 18446744073709551376#64) len' cap' 1 1 y p.targetTimespan
    with q₁ heap ⟨same, e', len₂, cap₂, less, fresh, slice, next'⟩
  · exact next.same (by region) (by region)
  · change Shown (reads G.p) 8 (_, 8)
    region
  · refine ⟨?_, ?_, ?_, ?_, Limbs.single ?_ (by omega) (by omega)⟩
    all_goals simp only [readMemory, BitVec.add_assoc, addLiterals]
    · rw [ite_eq_right (by omega)]
      rfl
    · rw [Int.natAbs_natCast]
  have room := next'.room
  have start' := next'.ptr
  simp only [BitVec.add_assoc, addLiterals] at room start'
  have quotient : (y / p.targetTimespan).toNat = y.toNat / p.targetTimespan := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le pos
    rw [← Int.natCast_ediv, Int.toNat_natCast, Int.toNat_natCast]
  rw [← quotient]
  refine leads_limit (m := m) (cost := cost) (len := len) (z := z) rt big math work code
    context tables types ints logger net node ready ?_ ?_ spill off obj words
    (value.same (by region) (by region)) few ?_ ?_ ?_ ?_
    (away_cons (by region) (away_cons (by region) (away_cons (by region)
      (away_cons (by region) (away_cons (by region) away_nil))))) slice next'
        (Int.ediv_nonneg pos (by omega)) some
      (by omega) ?_
  · xgo_midway
  · go_state
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The code that multiplies the target with the duration of the period returns
the bits of the new target. -/
theorem leads_product (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfc67d0#64 t o j) (net : NetworkAt G.base S a p)
      (node : NodeAt G.base S v h n)
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8)]
      [] (23 * G.fee + 1088) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (off : Away (r 4 + 18446744073709551256#64, 360) [(b, 32), (d, 8 * cap)])
    (obj : Shown (reads G.p) 8 (b, 32)) (words : Shown (reads G.p) 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (pos : 0 ≤ z) (some : 0 < p.powLimit) (many : 0 < k) (small : k < 2 ^ 63) (few' : len ≤ 40)
    (base : u 0 = b) (adjusted : readLE heap (r 4 + 18446744073709551360#64) 8 = BitVec.ofNat 64 k)
    : Leads G.p G.lib ⟨0x7b873b#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 0) = getCompact (if p.powLimit < z.toNat * k / p.targetTimespan then p.powLimit
          else z.toNat * k / p.targetTimespan) ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  xgo_resume 352
  xgo_run
  have plus : 0 ≤ (BitVec.ofNat 64 k).toInt := by
    rw [show (0 : Int) = (BitVec.ofNat 64 0).toInt from rfl, count_le (by omega) small]
    omega
  rw [ite_eq_right (count_ne_zero (by omega) many)]
  xgo_run
  simp only [ite_eq_right (not_lt.mpr plus)] at work code context ⊢
  have some' : k ≠ 0 := by omega
  xgo_call math.mul _ _ _ _ _ d (r 4 + 18446744073709551384#64) len cap 1 1 z k
    with q₁ heap ⟨e, len', cap', less, fresh, slice, next⟩
  · refine ⟨?_, ?_, ?_, ?_, Limbs.nil _ _⟩
    all_goals simp only [readMemory, BitVec.add_assoc, addLiterals]
    all_goals rfl
  · exact value.same (by region) (by region)
  · change Shown (reads G.p) 8 (_, 8)
    region
  · refine ⟨?_, ?_, ?_, ?_, Limbs.single ?_ (by omega) (by omega)⟩
    all_goals simp only [readMemory, BitVec.add_assoc, addLiterals]
    · rw [ite_eq_right (by omega)]
      rfl
    · rw [Int.natAbs_natCast]
  have product : (z * k).toNat = z.toNat * k := by
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le pos
    rw [← Int.natCast_mul, Int.toNat_natCast, Int.toNat_natCast]
  rw [← product]
  refine leads_quotient (m := m) (cost := cost) (len := len) (z := z) rt big math work code
    context tables types ints logger net node ready ?_ ?_ spill off obj words
    (value.same (by region) (by region)) few ?_ ?_ ?_ ?_
    (away_cons (by region) (away_cons (by region) (away_cons (by region)
      (away_cons (by region) (away_cons (by region) away_nil))))) slice next
        (Int.mul_nonneg pos (by omega)) some
      (by omega) ?_
  · xgo_midway
  · go_state
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
