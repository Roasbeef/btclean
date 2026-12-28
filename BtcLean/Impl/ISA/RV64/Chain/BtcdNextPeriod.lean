import BtcLean.Consensus.Pow.Retarget
import BtcLean.Impl.ISA.RV64.Chain.BtcdCompactToBig
import BtcLean.Impl.ISA.RV64.Chain.BtcdNextTarget

/-!
  # The end of a difficulty period in btcd on RV64

  At the end of a period `calcNextRequiredDifficulty` measures the time between
  the first and the last block of the period and keeps it between a quarter and
  four times the intended duration. The new target starts from the target of
  the last block, or of the first one under BIP 94.

  Checked claims:
  * `leads_period`: the code returns the compact form of the old target times
    `clampedTimespan`, divided by the intended duration, up to the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m heap : Memory} {p : PowParams}
  {t o f a v v' : Word} {cost n n' k : Nat} {h h' : BlockHeader}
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
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa87720#64 t o f) (net : NetworkAt G S a p) (node : NodeAt G S v h n)
    (node' : NodeAt G S v' h' n')
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)] [] (29 * G.fee + 1088) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (old : readLE heap (r 2 + 18446744073709551352#64) 8 = nodeTable)
    (old' : readLE heap (r 2 + 18446744073709551480#64) 8 = v')
    (some : 0 < p.powLimit) (many : 0 < k) (small : k < 2 ^ 63)
    (adjusted : u 5 = BitVec.ofNat 64 k)
    (pos : 0 < compactBig (if p.enforceBip94 then h'.bits else h.bits))
    (less : compactBig (if p.enforceBip94 then h'.bits else h.bits) < 2 ^ 256) :
    Leads G.p G.lib ⟨0x2ebd50#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 10) = getCompact
          (if p.powLimit < (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat * k /
              p.targetTimespan then p.powLimit
            else (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat * k /
              p.targetTimespan) ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  have shown : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
  have own : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0x5edb40#64 8 = 0x2dd208#64 :=
    tables.blockNode.constant.read 24 8 0x2dd208 (by decide)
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
  have first := table.first
  have shown₄ := node.shown
  have own₄ := node.own
  have bits := node.bits
  have shown₅ := node'.shown
  have own₅ := node'.own
  have bits' := node'.bits
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_run
  go_call leads_compactToBig rt big jumps work ints.bigInt ints.word
    with q₁ heap ⟨d, len, cap, fresh, fresh', obj, slice, apart, value, few⟩
  go_run
  rw [bitsOf_ofNat] at value
  cases bip : p.enforceBip94 with
  | false =>
    simp only [bip, flagWord, Bool.false_eq_true, ite_false] at first pos less ⊢
    go_run 44
    have short := short_of_lt (i := 4) value (by omega)
    refine leads_product (m := m) (cost := cost) (b := q₁ 10) (d := d) (len := len) (cap := cap) rt
      big math jumps work code context parts tables types ints logger net node ?_ frame spill link
      thread' (away_cons (by region) (away_cons (by region) away_nil)) (by region) (by region)
      (value.same (by region) (by region)) few (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_
      pos.le some many small (by omega) ?_ ?_
    · go_state
    all_goals try simp only [↓readPut, readMemory]
  | true =>
    simp only [bip, flagWord, ite_true] at first pos less ⊢
    go_run
    go_run
    go_call leads_compactToBig rt big jumps work ints.bigInt ints.word
      with q₂ heap ⟨d₂, len₂, cap₂, fresh₂, fresh₂', obj₂, slice₂, apart₂, value₂, few₂⟩
    rw [bitsOf_ofNat] at value₂
    have short := short_of_lt (i := 4) value₂ (by omega)
    refine leads_product (m := m) (cost := cost) (b := q₂ 10) (d := d₂) (len := len₂) (cap := cap₂)
      rt big math jumps work code context parts tables types ints logger net node ?_ frame spill
      link thread' (away_cons (by region) (away_cons (by region) away_nil)) (by region)
      (by region) value₂ few₂ (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_
      pos.le some many small (by omega) rfl ?_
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
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap) (parts : Linked G.p NextPart.image heap)
    (tables : BtcdTables G S) (types : LogTypes S) (ints : BtcdTypes S)
    (logger : Logger G S 0xa87720#64 t o f) (net : NetworkAt G S a p)
    (chain : ChainAt G S v (h :: l))
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56)], cost, m⟩ (r 2 + 18446744073709551248#64) (G.deep + 128)
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)]
      [(r 2 + 18446744073709551248#64, 368), (r 2 + 8#64, 56)] [] (29 * G.fee + 1088) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551248#64, 368))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : u 2 = r 2 + 18446744073709551248#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551248#64) 8 = r 1)
    (last : readLE heap (r 2 + 8#64) 8 = nodeTable) (last' : readLE heap (r 2 + 16#64) 8 = v)
    (slot : readLE heap (r 2 + 48#64) 8 = chainTable) (slot' : readLE heap (r 2 + 56#64) 8 = a)
    (some : 0 < p.powLimit) (boundary : (l.length + 1) % p.interval = 0)
    (first : (h :: l)[p.interval - 1]? = .some h')
    (pos : 0 < compactBig (if p.enforceBip94 then h'.bits else h.bits))
    (less : compactBig (if p.enforceBip94 then h'.bits else h.bits) < 2 ^ 256) :
    Leads G.p G.lib ⟨0x2ebcbc#64, u, heap⟩
      (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] cost fun q _ =>
        bitsOf (q 10) = getCompact
          (if p.powLimit < (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat *
              p.clampedTimespan h.time h'.time / p.targetTimespan then p.powLimit
            else (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat *
              p.clampedTimespan h.time h'.time / p.targetTimespan) ∧ q 11 = 0#64 ∧
          q 12 = 0#64) := by
  have shown : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
  have own : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
  have nodeRelative : readLE S.start 0x5edb58#64 8 = 0x2dd248#64 :=
    tables.blockNode.constant.read 48 8 0x2dd248 (by decide)
  have nodeTime : readLE S.start 0x5edb60#64 8 = 0x2dd218#64 :=
    tables.blockNode.constant.read 56 8 0x2dd218 (by decide)
  have shown₂ : Shown G.p.readable 8 (0x5ee548#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0x5ee548#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0x5ee560#64 8 = 0x2fc9a0#64 :=
    tables.chain.constant.read 24 8 0x2fc9a0 (by decide)
  have maximum : readLE S.start 0x5ee578#64 8 = 0x2fc9c0#64 :=
    tables.chain.constant.read 48 8 0x2fc9c0 (by decide)
  have minimum : readLE S.start 0x5ee580#64 8 = 0x2fc9b0#64 :=
    tables.chain.constant.read 56 8 0x2fc9b0 (by decide)
  have shown₁ := net.shown
  have own₁ := net.own
  have blocks := net.interval
  have least := net.least
  have most := net.most
  have one := net.some
  have few := net.few
  have shown₄ := chain.1.shown
  have own₄ := chain.1.own
  have time := chain.1.time
  have low := chain.1.low
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rw [height_signed few]
  go_run
  have ends : p.interval ≤ l.length + 1 :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero boundary)
  have word := count_pred (p.interval - 1)
  rw [Nat.sub_add_cancel one] at word
  rw [word]
  go_call leads_nodeRelative code (h := h) (l := l) (d := p.interval - 1) with q₁ heap behind
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp first
  rw [List.drop_eq_getElem_cons inside, eq] at behind
  obtain ⟨chain', at_⟩ := behind
  rw [ite_eq_right (by cases ·)] at at_
  have shown₅ := chain'.1.shown
  have own₅ := chain'.1.own
  have time' := chain'.1.time
  go_run
  go_run
  go_run
  go_run
  have table := net.params
  have small := table.small
  have long := table.long
  have range := p.clampedTimespan_mem h.time h'.time
  rw [span_int, count_int (by omega)]
  by_cases low : (p.targetTimespan / 4 : Nat) ≤ (h.time.toNat : Int) - h'.time.toNat
  · rw [ite_eq_left low]
    go_run
    go_run
    rw [span_int, count_int (by omega)]
    by_cases high : ((p.targetTimespan * 4 : Nat) : Int) < (h.time.toNat : Int) - h'.time.toNat
    · rw [ite_eq_left high]
      go_run
      go_run 148
      refine leads_base (m := m) (cost := cost) (v' := q₁ 11)
        (k := p.clampedTimespan h.time h'.time) rt big math jumps work code context parts
        tables types ints logger net chain.1 chain'.1 ?_ frame spill link thread' ‹_› ‹_›
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ some (by omega) (by omega) ?_ pos less
      · go_state
      all_goals simp only [↓readPut, readMemory]
      rw [clamped_high high]
    · rw [ite_eq_right high]
      go_run 148
      refine leads_base (m := m) (cost := cost) (v' := q₁ 11)
        (k := p.clampedTimespan h.time h'.time) rt big math jumps work code context parts
        tables types ints logger net chain.1 chain'.1 ?_ frame spill link thread' ‹_› ‹_›
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ some (by omega) (by omega) ?_ pos less
      · go_state
      all_goals simp only [↓readPut, readMemory]
      exact clamped_same low (not_lt.mp high)
  · rw [ite_eq_right low]
    go_run
    go_run 148
    refine leads_base (m := m) (cost := cost) (v' := q₁ 11)
        (k := p.clampedTimespan h.time h'.time) rt big math jumps work code context parts
        tables types ints logger net chain.1 chain'.1 ?_ frame spill link thread' ‹_› ‹_›
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ some (by omega) (by omega) ?_ pos less
    · go_state
    all_goals simp only [↓readPut, readMemory]
    rw [clamped_low (not_le.mp low)]

end BtcLean.Impl.ISA.RV64.Chain
