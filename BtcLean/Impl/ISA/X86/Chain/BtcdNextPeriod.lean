import BtcLean.Consensus.Pow.Retarget
import BtcLean.Impl.ISA.X86.Chain.BtcdCompactToBig
import BtcLean.Impl.ISA.X86.Chain.BtcdNextTarget

/-!
  # The end of a difficulty period in btcd on x86-64

  At the end of a period `calcNextRequiredDifficulty` measures the time between
  the first and the last block of the period and keeps it between a quarter and
  four times the intended duration. The new target starts from the target of
  the last block, or of the first one under BIP 94.

  Checked claims:
  * `leads_period`: the code returns the compact form of the old target times
    `clampedTimespan`, divided by the intended duration, up to the limit.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Big ChainAt Given NetworkAt NodeAt Now count_pred flagWord)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m heap : Memory} {p : PowParams}
  {f g : Flags} {fs : Word}
  {t o j a v v' : Word} {cost n n' k : Nat} {h h' : BlockHeader}
  {l : List BlockHeader}

/-- A small integer has few words. -/
private theorem short_of_lt {b d : Word} {len cap i : Nat} {z : Int} (value : Big m b d len cap z)
    (less : z.natAbs < 2 ^ (64 * i)) : len ≤ i := by
  by_contra long
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
    ((value.limbs.high (by omega)).trans_lt less)
  omega

set_option maxRecDepth 65536 in
/-- The code that decodes the old target. -/
private theorem leads_base (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfc67d0#64 t o j) (net : NetworkAt G.base S a p)
      (node : NodeAt G.base S v h n)
    (node' : NodeAt G.base S v' h' n')
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8)] []
        (29 * G.fee + 1088) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (old : readLE heap (r 4 + 18446744073709551352#64) 8 = nodeTable)
    (old' : readLE heap (r 4 + 18446744073709551472#64) 8 = v')
    (some : 0 < p.powLimit) (many : 0 < k) (small : k < 2 ^ 63)
    (adjusted : u 1 = BitVec.ofNat 64 k)
    (pos : 0 < compactBig (if p.enforceBip94 then h'.bits else h.bits))
    (less : compactBig (if p.enforceBip94 then h'.bits else h.bits) < 2 ^ 256) :
    Leads G.p G.lib ⟨0x7b86d5#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 0) = getCompact
          (if p.powLimit < (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat * k /
              p.targetTimespan then p.powLimit
            else (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat * k /
              p.targetTimespan) ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  have shown : Shown (reads G.p) 8 (0xb13200#64, 64) := tables.blockNode.shown
  have own : Within S.I (0xb13200#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0xb13218#64 8 = 0x7a5740#64 :=
    tables.blockNode.constant.read 24 8 0x7a5740 (by decide)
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
  have first := table.first
  have shown₄ : Shown (reads G.p) _ _ := node.shown
  have own₄ := node.own
  have bits := node.bits
  have shown₅ : Shown (reads G.p) _ _ := node'.shown
  have own₅ := node'.own
  have bits' := node'.bits
  xgo_resume 352
  xgo_run
  xgo_run
  xgo_run
  xgo_call leads_compactToBig rt big work ints.bigInt ints.word
    with q₁ heap ⟨d, len, cap, fresh, fresh', obj, slice, apart, value, few⟩
  rw [narrow_ofNat, wide_small (UInt32.toNat_lt _), bitsOf_ofNat] at value
  xgo_run
  xgo_run
  xgo_run
  cases bip : p.enforceBip94 with
  | false =>
    simp only [bip, flagWord, Bool.false_eq_true, ite_false] at first pos less ⊢
    rw [ite_eq_left (by decide)]
    xgo_run 891
    have short := short_of_lt (i := 4) value (by omega)
    refine leads_product (m := m) (cost := cost) (b := q₁ 0) (d := d) (len := len) (cap := cap) rt
      big math work code context tables types ints logger net node ready ?_ ?_ spill
        (away_cons (by region) (away_cons (by region) away_nil)) (by region) (by region)
      (value.same (by region) (by region)) few ?_ ?_ ?_ ?_
      pos.le some many small (by omega) ?_ ?_
    · xgo_midway
    · go_state
    all_goals try simp only [↓readPut, readMemory]
  | true =>
    simp only [bip, flagWord, ite_true] at first pos less ⊢
    rw [ite_eq_right (by decide)]
    xgo_run
    xgo_run
    xgo_run
    xgo_call leads_compactToBig rt big work ints.bigInt ints.word
      with q₂ heap ⟨d₂, len₂, cap₂, fresh₂, fresh₂', obj₂, slice₂, apart₂, value₂, few₂⟩
    rw [narrow_ofNat, wide_small (UInt32.toNat_lt _), bitsOf_ofNat] at value₂
    have short := short_of_lt (i := 4) value₂ (by omega)
    refine leads_product (m := m) (cost := cost) (b := q₂ 0) (d := d₂) (len := len₂) (cap := cap₂)
      rt big math work code context tables types ints logger net node ready ?_ ?_ spill
        (away_cons (by region) (away_cons (by region) away_nil)) (by region)
      (by region) value₂ few₂ ?_ ?_ ?_ ?_
      pos.le some many small (by omega) rfl ?_
    · xgo_midway
    · go_state
    all_goals simp only [readMemory]

private theorem count_int {n : Nat} (small : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

/-- The difference of two times as a signed number. -/
private theorem span_int (x y : UInt32) :
    (BitVec.ofNat 64 x.toNat - BitVec.ofNat 64 y.toNat).toInt = (x.toNat : Int) - y.toNat := by
  have one := x.toNat_lt
  have two := y.toNat_lt
  rw [BitVec.toInt_sub, count_int (by omega), count_int (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem clamped_low {x y : UInt32}
    (low : (x.toNat : Int) - y.toNat < (p.targetTimespan / 4 : Nat)) :
    p.clampedTimespan x y = p.targetTimespan / 4 := by
  unfold PowParams.clampedTimespan
  simp only
  split_ifs <;> omega

private theorem clamped_high {x y : UInt32}
    (high : (p.targetTimespan * 4 : Nat) < (x.toNat : Int) - y.toNat) :
    p.clampedTimespan x y = p.targetTimespan * 4 := by
  unfold PowParams.clampedTimespan
  simp only
  split_ifs <;> omega

private theorem clamped_same {x y : UInt32}
    (low : (p.targetTimespan / 4 : Nat) ≤ (x.toNat : Int) - y.toNat)
    (high : (x.toNat : Int) - y.toNat ≤ (p.targetTimespan * 4 : Nat)) :
    BitVec.ofNat 64 x.toNat - BitVec.ofNat 64 y.toNat =
      BitVec.ofNat 64 (p.clampedTimespan x y) := by
  have eq : p.clampedTimespan x y = x.toNat - y.toNat := by
    unfold PowParams.clampedTimespan
    simp only
    split_ifs <;> omega
  have := x.toNat_lt
  rw [eq]
  apply BitVec.eq_of_toInt_eq
  rw [span_int, count_int (by omega)]
  omega

set_option maxRecDepth 65536 in
/-- The code at the end of a period returns the bits of the new target. -/
theorem leads_period (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xfc67d0#64 t o j) (net : NetworkAt G.base S a p)
    (chain : ChainAt G.base S v (h :: l))
    (ready : Ready G S r m [(r 4 + 8#64, 56)] [] (G.deep + 128 + 360) cost)
    (mid : Midway G 352 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56)], cost, m⟩ (r 4 + 18446744073709551256#64)
      (G.deep + 128)
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56)]
      [(r 4 + 18446744073709551256#64, 360), (r 4 + 8#64, 56), (r 4, 8)] []
        (29 * G.fee + 1088) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (last : readLE heap (r 4 + 8#64) 8 = nodeTable) (last' : readLE heap (r 4 + 16#64) 8 = v)
    (slot : readLE heap (r 4 + 48#64) 8 = chainTable) (slot' : readLE heap (r 4 + 56#64) 8 = a)
    (some : 0 < p.powLimit) (boundary : (l.length + 1) % p.interval = 0)
    (first : (h :: l)[p.interval - 1]? = .some h')
    (pos : 0 < compactBig (if p.enforceBip94 then h'.bits else h.bits))
    (less : compactBig (if p.enforceBip94 then h'.bits else h.bits) < 2 ^ 256) :
    Leads G.p G.lib ⟨0x7b85cf#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64NextDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 0) = getCompact
          (if p.powLimit < (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat *
              p.clampedTimespan h.time h'.time / p.targetTimespan then p.powLimit
            else (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat *
              p.clampedTimespan h.time h'.time / p.targetTimespan) ∧ q 3 = 0#64 ∧
          q 1 = 0#64) := by
  have shown : Shown (reads G.p) 8 (0xb13200#64, 64) := tables.blockNode.shown
  have own : Within S.I (0xb13200#64, 64) := tables.blockNode.constant.own
  have nodeRelative : readLE S.start 0xb13230#64 8 = 0x7a57a0#64 :=
    tables.blockNode.constant.read 48 8 0x7a57a0 (by decide)
  have nodeTime : readLE S.start 0xb13238#64 8 = 0x7a5760#64 :=
    tables.blockNode.constant.read 56 8 0x7a5760 (by decide)
  have shown₂ : Shown (reads G.p) 8 (0xb14f50#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0xb14f50#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0xb14f68#64 8 = 0x7cd5a0#64 :=
    tables.chain.constant.read 24 8 0x7cd5a0 (by decide)
  have maximum : readLE S.start 0xb14f80#64 8 = 0x7cd5e0#64 :=
    tables.chain.constant.read 48 8 0x7cd5e0 (by decide)
  have minimum : readLE S.start 0xb14f88#64 8 = 0x7cd5c0#64 :=
    tables.chain.constant.read 56 8 0x7cd5c0 (by decide)
  have shown₁ : Shown (reads G.p) _ _ := net.shown
  have own₁ := net.own
  have blocks := net.interval
  have least := net.least
  have most := net.most
  have one := net.some
  have few := net.few
  have shown₄ : Shown (reads G.p) _ _ := chain.1.shown
  have own₄ := chain.1.own
  have time := chain.1.time
  have low := chain.1.low
  xgo_resume 352
  xgo_run
  xgo_run
  rw [narrow_ofNat, wide_small (by omega)]
  xgo_run
  have ends : p.interval ≤ l.length + 1 :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero boundary)
  have word := count_pred (p.interval - 1)
  rw [Nat.sub_add_cancel one] at word
  rw [word]
  xgo_call leads_nodeRelative code (h := h) (l := l) (d := p.interval - 1) with q₁ heap behind
  · rw [narrow_ofNat, wide_small (by omega)]
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp first
  rw [List.drop_eq_getElem_cons inside, eq] at behind
  obtain ⟨chain', at_⟩ := behind
  rw [ite_eq_right (by cases ·)] at at_
  have shown₅ : Shown (reads G.p) _ _ := chain'.1.shown
  have own₅ := chain'.1.own
  have time' := chain'.1.time
  xgo_run
  xgo_run
  xgo_run
  xgo_run
  xgo_run
  xgo_run
  xgo_run
  have table := net.params
  have small := table.small
  have long := table.long
  have range := p.clampedTimespan_mem h.time h'.time
  rw [span_int, count_int (by omega)]
  by_cases low : (p.targetTimespan / 4 : Nat) ≤ (h.time.toNat : Int) - h'.time.toNat
  · rw [ite_eq_left low]
    xgo_run
    xgo_run
    xgo_run
    rw [span_int, count_int (by omega)]
    by_cases high : ((p.targetTimespan * 4 : Nat) : Int) < (h.time.toNat : Int) - h'.time.toNat
    · rw [ite_eq_left high]
      xgo_run
      xgo_run
      xgo_run 789
      refine leads_base (m := m) (cost := cost) (v' := q₁ 3)
        (k := p.clampedTimespan h.time h'.time) rt big math work code context
        tables types ints logger net chain.1 chain'.1 ready ?_ ?_ spill ?_ ?_ ?_ ?_
        ?_ ?_ some (by omega) (by omega) ?_ pos less
      · xgo_midway
      · go_state
      all_goals simp only [↓readPut, readMemory]
      rw [clamped_high high]
    · rw [ite_eq_right high]
      xgo_run 789
      refine leads_base (m := m) (cost := cost) (v' := q₁ 3)
        (k := p.clampedTimespan h.time h'.time) rt big math work code context
        tables types ints logger net chain.1 chain'.1 ready ?_ ?_ spill ?_ ?_ ?_ ?_
        ?_ ?_ some (by omega) (by omega) ?_ pos less
      · xgo_midway
      · go_state
      all_goals simp only [↓readPut, readMemory]
      exact clamped_same low (not_lt.mp high)
  · rw [ite_eq_right low]
    xgo_run
    xgo_run
    xgo_run 789
    refine leads_base (m := m) (cost := cost) (v' := q₁ 3)
        (k := p.clampedTimespan h.time h'.time) rt big math work code context
        tables types ints logger net chain.1 chain'.1 ready ?_ ?_ spill ?_ ?_ ?_ ?_
        ?_ ?_ some (by omega) (by omega) ?_ pos less
    · xgo_midway
    · go_state
    all_goals simp only [↓readPut, readMemory]
    rw [clamped_low (not_le.mp low)]

end BtcLean.Impl.ISA.X86.Chain
