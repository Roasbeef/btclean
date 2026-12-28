import BtcLean.Impl.ISA.RV64.Chain.BtcdBigToCompact
import BtcLean.Impl.ISA.RV64.Chain.BtcdRetargetLogs
import BtcLean.Impl.ISA.RV64.Chain.SecondsWord

/-!
  # The end of btcd's difficulty adjustment on RV64

  At the end `calcNextRequiredDifficulty` multiplies the old target with the
  duration of the period, divides by the intended duration, compares with the
  proof of work limit, and encodes the result.

  Checked claims:
  * `leads_product`: the code returns the compact form of the quotient, or of
    the limit when the quotient is above the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m heap : Memory} {p : PowParams}
  {t o f a w b d v e : Word} {cost len cap n len' cap' k : Nat} {z y : Int} {h : BlockHeader}

set_option maxRecDepth 65536 in
/-- The code that encodes the new target. The integer on the stack has it. -/
private theorem leads_encode (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa87720#64 t o f) (net : NetworkAt G S a p) (node : NodeAt G S v h n)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (e, 8 * cap'), (r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [] (21 * G.fee + 1088) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (off : Away (r 2 + 18446744073709551248#64, 368) [(b, 32), (d, 8 * cap)])
    (obj : Shown G.p.readable 8 (b, 32)) (words : Shown G.p.readable 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (off' : Away (e, 8 * cap') [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56), (b, 32),
      (d, 8 * cap)])
    (words' : Owned G.p.readable G.p.writable 8 (e, 8 * cap'))
    (next : Big heap (r 2 + 18446744073709551552#64) e len' cap' y) (pos : 0 ≤ y) (few' : cap' ≤ 64)
    (target : readLE heap (r 2 + 18446744073709551472#64) 8 = b)
    : Leads G.p G.lib ⟨0x2ebf0c#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 10) = getCompact y.toNat ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call leads_bigToCompact (d := e) (len := len') (cap := cap') (z := y) rt math jumps work ints
    with q heap bits
  rw [← bits]
  refine leads_logHeight (m := m) (cost := cost) (len := len) (z := z) rt big jumps work code
    context parts tables types ints logger net node ?_ frame spill link thread' off obj words ?_ few
    (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_
  · go_state
  · exact value.same (by region) (by region)
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The code that lowers the new target to the limit of the network. -/
private theorem leads_limit (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa87720#64 t o f) (net : NetworkAt G S a p) (node : NodeAt G S v h n)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(e, 8 * cap'), (r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (e, 8 * cap'), (r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [] (21 * G.fee + 1088) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (off : Away (r 2 + 18446744073709551248#64, 368) [(b, 32), (d, 8 * cap)])
    (obj : Shown G.p.readable 8 (b, 32)) (words : Shown G.p.readable 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (off' : Away (e, 8 * cap') [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56), (b, 32),
      (d, 8 * cap)])
    (words' : Owned G.p.readable G.p.writable 8 (e, 8 * cap'))
    (next : Big heap (r 2 + 18446744073709551552#64) e len' cap' y)
    (pos : 0 ≤ y) (some : 0 < p.powLimit) (few' : cap' ≤ 64)
    (target : readLE heap (r 2 + 18446744073709551472#64) 8 = b)
    : Leads G.p G.lib ⟨0x2ebe3a#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 10) = getCompact (if p.powLimit < y.toNat then p.powLimit else y.toNat) ∧
          q 11 = 0#64 ∧ q 12 = 0#64) := by
  have shown₂ : Shown G.p.readable 8 (0x5ee548#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0x5ee548#64, 72) := tables.chain.constant.own
  have params : readLE S.start 0x5ee568#64 8 = 0x2fc990#64 :=
    tables.chain.constant.read 32 8 0x2fc990 (by decide)
  have shown₁ := net.shown
  have field₁ := net.field
  have table := net.params
  generalize ptr : readLE S.start (a + 48#64) 8 = q at table
  have shown₃ := table.shown
  have own₃ := table.own
  obtain ⟨d₁, len₁, cap₁, limit⟩ := table.limit
  generalize ptr₁ : readLE S.start (q + 104#64) 8 = c at limit
  have shown₄ := limit.shown
  have own₄ := limit.own
  have words₄ := limit.words
  have inner₄ := limit.inner
  have value₄ := limit.value
  replace now := (now.input own₄).input inner₄
  have still := now.world.still
  have skirts := now.skirts
  replace value₄ : Big heap c d₁ len₁ cap₁ p.powLimit := value₄.same
    (same_still (fun _ _ => rfl) still own₄) (same_still (fun _ _ => rfl) still inner₄)
  have start := limit.value.ptr
  have length := limit.value.size
  have sign := limit.value.sign
  have room := next.room
  have start' := next.ptr
  simp only [BitVec.add_assoc, addLiterals] at room start'
  rw [ite_eq_right (by omega)] at sign
  go_run
  go_run
  go_call big.cmp _ _ _ e d₁ len' cap' len₁ cap₁ y p.powLimit with q₁ heap order
  replace next : Big heap (r 2 + 18446744073709551552#64) e len' cap' y :=
    next.same (by region) (by region)
  replace value₄ : Big heap c d₁ len₁ cap₁ p.powLimit := value₄.same (by region) (by region)
  replace value : Big heap b d len cap z := value.same (by region) (by region)
  have fit := next.limbs.fit
  have fit₄ := value₄.limbs.fit
  have few₄ := limit.few
  go_run
  refine leads_branch (fun below => ?_) fun above => ?_
  · have low : ¬p.powLimit < y.toNat := fun lt =>
      absurd ((orderWord_pos y p.powLimit).mpr (by omega)) (not_lt.mpr below)
    rw [ite_eq_right low]
    go_run 210
    refine leads_encode (m := m) (cost := cost) (len := len) (z := z) rt big math jumps work code
      context parts tables types ints logger net node ?_ frame spill link thread' off obj words
      (value.same (by region) (by region)) few (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ off'
      words' (next.same (by region) (by region)) pos few' ?_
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
    go_run
    go_run
    rw [ite_eq_right (ne_of_apart (n := 32) (k := 32) (by region) (by decide) (by decide))]
    go_run
    rw [ite_eq_right (not_lt.mpr ((count_le (by omega) (by omega)).mpr (by omega)))]
    go_run
    rw [ite_eq_right (lt_irrefl _)]
    go_run
    rw [ite_eq_right (ne_of_apart (n := 8 * cap') (k := 8 * cap₁) (by region) (by omega)
      (by omega))]
    go_run
    rw [count_shift]
    have target₁ := owned_prefix (i := 1) (k := 8 * len₁) words' (by omega) (by decide)
    have source := shown_prefix (i := 1) (k := 8 * len₁) words₄ (by omega) (by decide)
    refine leads_have (fun heap => Limbs heap d₁ len₁ cap₁ (p.powLimit : Int).natAbs)
      (value₄.limbs.same (by region)) fun old => ?_
    go_call rt.memmove _ _ _ (8 * len₁) with q₂ heap copy
    have limbs : Limbs heap e len₁ cap' (p.powLimit : Int).natAbs :=
      ⟨by omega, by omega, copy.number.trans old.value, old.high⟩
    go_run 210
    rw [show getCompact p.powLimit = getCompact (p.powLimit : Int).toNat by rw [Int.toNat_natCast]]
    refine leads_encode (m := m) (cost := cost) (len := len) (z := z) (len' := len₁) rt big math
      jumps work code context parts tables types ints logger net node ?_ frame spill link thread'
      off obj words (value.same (by region) (by region)) few (by assumption) (by assumption)
      ?_ ?_ ?_ ?_ ?_ off' words' ⟨?_, ?_, ?_, ?_, limbs.same (by region)⟩ (by omega) few' ?_
    · go_state
    all_goals simp only [readMemory, BitVec.add_assoc, addLiterals]
    rw [ite_eq_right (by omega)]
    rfl

set_option maxRecDepth 65536 in
/-- The code that divides by the intended duration of a period returns the bits
of the quotient, or of the proof of work limit when the quotient is above it. -/
private theorem leads_quotient (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa87720#64 t o f) (net : NetworkAt G S a p) (node : NodeAt G S v h n)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(e, 8 * cap'), (r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (e, 8 * cap'), (r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(e, 8 * cap')] (22 * G.fee + 1088) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (off : Away (r 2 + 18446744073709551248#64, 368) [(b, 32), (d, 8 * cap)])
    (obj : Shown G.p.readable 8 (b, 32)) (words : Shown G.p.readable 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (off' : Away (e, 8 * cap') [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56), (b, 32),
      (d, 8 * cap)])
    (words' : Owned G.p.readable G.p.writable 8 (e, 8 * cap'))
    (next : Big heap (r 2 + 18446744073709551552#64) e len' cap' y)
    (pos : 0 ≤ y) (some : 0 < p.powLimit) (few' : cap' ≤ 58)
    (target : readLE heap (r 2 + 18446744073709551472#64) 8 = b)
    : Leads G.p G.lib ⟨0x2ebdd8#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 10) = getCompact (if p.powLimit < y.toNat / p.targetTimespan then p.powLimit
          else y.toNat / p.targetTimespan) ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have shown₂ : Shown G.p.readable 8 (0x5ee548#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0x5ee548#64, 72) := tables.chain.constant.own
  have params : readLE S.start 0x5ee568#64 8 = 0x2fc990#64 :=
    tables.chain.constant.read 32 8 0x2fc990 (by decide)
  have shown₁ := net.shown
  have field₁ := net.field
  have table := net.params
  generalize ptr : readLE S.start (a + 48#64) 8 = q at table
  have shown₃ := table.shown
  have own₃ := table.own
  have timespan := table.timespan
  have small := table.small
  have own₄ : Within S.I (0x5e2b68#64, 8) := tables.billionInverse.constant.own
  have shown₄ : Shown G.p.readable 8 (0x5e2b68#64, 8) := tables.billionInverse.shown
  have inverse : readLE S.start 0x5e2b68#64 8 = 0x44b82fa09b5a52cc#64 :=
    tables.billionInverse.constant.read 0 8 0x44b82fa09b5a52cc (by decide)
  have still := now.world.still
  have skirts := now.skirts
  have long : 0 < p.targetTimespan := by
    by_contra zero
    have := net.some
    rw [PowParams.interval, Nat.eq_zero_of_not_pos zero, Nat.zero_div] at this
    exact absurd this (lt_irrefl _)
  go_run
  go_run
  have plus : 0 ≤ (BitVec.ofNat 64 p.targetTimespan).toInt := by
    rw [show (0 : Int) = (BitVec.ofNat 64 0).toInt from rfl, count_le (by omega) (by omega)]
    omega
  rw [seconds_word (by omega), seconds_sign (by omega), BitVec.sub_zero, ite_eq_left plus]
  go_run
  rw [ite_eq_right (count_ne_zero (by omega) long)]
  go_run
  simp only [ite_eq_right (not_lt.mpr plus)] at jumps work code context parts ⊢
  have fit := next.limbs.fit
  have some' : p.targetTimespan ≠ 0 := by omega
  go_call math.divSelf _ _ _ e (r 2 + 18446744073709551376#64) len' cap' 1 1 y p.targetTimespan
    with q₁ heap ⟨same, e', len₂, cap₂, less, fresh, slice, next'⟩
  · exact next.same (by region) (by region)
  · change Shown G.p.readable 8 (_, 8)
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
  refine leads_limit (m := m) (cost := cost) (len := len) (z := z) rt big math jumps work code
    context parts tables types ints logger net node ?_ frame spill link thread' off obj words
    (value.same (by region) (by region)) few (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_
    (away_cons (by region) (away_cons (by region) (away_cons (by region)
      (away_cons (by region) away_nil)))) slice next' (Int.ediv_nonneg pos (by omega)) some
      (by omega) ?_
  · go_state
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The code that multiplies the target with the duration of the period returns
the bits of the new target. -/
theorem leads_product (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa87720#64 t o f) (net : NetworkAt G S a p) (node : NodeAt G S v h n)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(b, 32), (d, 8 * cap), (r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [] (23 * G.fee + 1088) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (off : Away (r 2 + 18446744073709551248#64, 368) [(b, 32), (d, 8 * cap)])
    (obj : Shown G.p.readable 8 (b, 32)) (words : Shown G.p.readable 8 (d, 8 * cap))
    (value : Big heap b d len cap z) (few : cap ≤ 64)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (pos : 0 ≤ z) (some : 0 < p.powLimit) (many : 0 < k) (small : k < 2 ^ 63) (few' : len ≤ 40)
    (base : u 10 = b) (adjusted : readLE heap (r 2 + 18446744073709551360#64) 8 = BitVec.ofNat 64 k)
    : Leads G.p G.lib ⟨0x2ebd8e#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 10) = getCompact (if p.powLimit < z.toNat * k / p.targetTimespan then p.powLimit
          else z.toNat * k / p.targetTimespan) ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have still := now.world.still
  have skirts := now.skirts
  go_run
  have plus : 0 ≤ (BitVec.ofNat 64 k).toInt := by
    rw [show (0 : Int) = (BitVec.ofNat 64 0).toInt from rfl, count_le (by omega) small]
    omega
  rw [ite_eq_left plus]
  go_run
  rw [ite_eq_right (count_ne_zero (by omega) many)]
  go_run
  simp only [ite_eq_right (not_lt.mpr plus)] at jumps work code context parts ⊢
  have some' : k ≠ 0 := by omega
  go_call math.mul _ _ _ d (r 2 + 18446744073709551384#64) len cap 1 1 z k
    with q₁ heap ⟨e, len', cap', less, fresh, slice, next⟩
  · refine ⟨?_, ?_, ?_, ?_, Limbs.nil _ _⟩
    all_goals simp only [readMemory, BitVec.add_assoc, addLiterals]
    all_goals rfl
  · exact value.same (by region) (by region)
  · change Shown G.p.readable 8 (_, 8)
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
  refine leads_quotient (m := m) (cost := cost) (len := len) (z := z) rt big math jumps work code
    context parts tables types ints logger net node ?_ frame spill link thread' off obj words
    (value.same (by region) (by region)) few (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_
    (away_cons (by region) (away_cons (by region) (away_cons (by region)
      (away_cons (by region) away_nil)))) slice next (Int.mul_nonneg pos (by omega)) some
      (by omega) ?_
  · go_state
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
