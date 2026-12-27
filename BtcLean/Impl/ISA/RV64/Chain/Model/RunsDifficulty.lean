import BtcLean.Impl.ISA.RV64.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.RV64.Chain.BtcdNextDifficulty
import BtcLean.Impl.ISA.RV64.Chain.Go.Weaken
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsCall
import BtcLean.Impl.ISA.RV64.Chain.Model.NetworkBytes
import BtcLean.Impl.ISA.RV64.Chain.Model.Nodes

/-!
  # btcd's checks of a header against its chain run in the simple program

  A chain here has up to 4000 blocks, which is almost two periods of the main
  network.

  Checked claims:
  * `runs_medianTime`: CalcPastMedianTime returns for each such chain. So its
    theorem says something.
  * `runs_noTimeWarp`: the same for assertNoTimeWarp and all heights and times.
  * `runs_testNetDifficulty`: the same for findPrevTestNetDifficulty and each
    network.
  * `runs_nextDifficulty`: the same for calcNextRequiredDifficulty, each network
    and each time.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Go Wide

variable {S : Given} {p : PowParams} {h : BlockHeader} {l : List BlockHeader}

/-- A chain and a network in memory. -/
def chainAndNetwork (l : List BlockHeader) (p : PowParams) : List (BitVec 8) :=
  chainBytes 0x0f001000 l ++ networkBytes (0x0f001000 + 256 * l.length) p

/-- They are small. -/
theorem chainAndNetwork_length (few : l.length ≤ 4000) (limit : p.powLimit ≤ 2 ^ 256) :
    (chainAndNetwork l p).length ≤ 0x100000 := by
  have words : Nat.size p.powLimit ≤ 257 := (Nat.size_le_size limit).trans_eq Nat.size_pow
  rw [chainAndNetwork, List.length_append, chainBytes_length (by omega), networkBytes_length,
    digits]
  omega

/-- The parameters of a network that btcd can use. -/
structure Usable (p : PowParams) : Prop where
  /-- The limit has at most 257 bits. -/
  limit : p.powLimit ≤ 2 ^ 256
  /-- The duration of a period is small. -/
  small : p.targetTimespan * 4 < 2 ^ 32
  /-- A quarter of it is not zero. -/
  long : 4 ≤ p.targetTimespan
  /-- A period has blocks. -/
  some : 0 < p.interval

/-- The main network is usable. -/
theorem mainnet_usable : Usable .mainnet := ⟨by decide, by decide, by decide, by decide⟩

/-- The bytes give a chain and a network. -/
theorem Holds.both (at_ : Holds S 0x0f001000 (chainAndNetwork (h :: l) p))
    (few : l.length < 4000) (usable : Usable p) :
    CtxAt simple S nodeTable (BitVec.ofNat 64 (0x0f001000 + 256 * l.length)) (h :: l) ∧
      NetworkAt simple S (BitVec.ofNat 64 (0x0f001000 + 256 * (l.length + 1))) p := by
  have few' : (h :: l).length ≤ 4096 := by
    rw [List.length_cons]
    omega
  have chain := at_.left.chain (serve := fun pc => (table.lookup pc).getD id) (by decide)
    (by decide) few'
  have right := at_.right
  rw [chainBytes_length few', List.length_cons] at right
  rw [tip, ite_eq_right (by cases ·), List.length_cons, Nat.add_sub_cancel] at chain
  exact ⟨⟨chain, (ite_eq_right (by cases ·)).symm⟩,
    right.network (by omega) usable.limit usable.small usable.long usable.some⟩

/-- CalcPastMedianTime returns in this program. -/
theorem runs_medianTime (h : BlockHeader) (l : List BlockHeader) (few : l.length < 4000) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      CtxAt G S (r 10) (r 11) (h :: l) ∧
      Leads G.p G.lib ⟨btcdRV64MedianTimeBase, r, m⟩
        (Returned G ⟨btcdRV64MedianTimeBase, r, m⟩ [(r 2 + 8#64, 16)] (3 * G.fee + 176) fun q _ =>
          q 10 = 0#64 ∧ q 11 = BitVec.ofNat 64 (medianTimePast (h :: l) + epoch) ∧
            q 12 = localZone) := by
  obtain ⟨S, r, m, args, call⟩ := exists_call (chainAndNetwork (h :: l) .mainnet)
    (chainAndNetwork_length (by rw [List.length_cons]; omega) mainnet_usable.limit)
    (fun k => if k = 10 then nodeTable else BitVec.ofNat 64 (0x0f001000 + 256 * l.length))
    (spill := 16) (depth := 72) (calls := 4) (by decide) (by decide) (by decide)
  have one : r 10 = nodeTable := args 10 (by decide) (by decide) (by decide)
  have two : r 11 = BitVec.ofNat 64 (0x0f001000 + 256 * l.length) :=
    args 11 (by decide) (by decide) (by decide)
  obtain ⟨chain, -⟩ := call.holds.both few mainnet_usable
  rw [← one, ← two] at chain
  have enough : 3 * simple.fee + 176 ≤ 4 * simple.fee := by
    have : simple.fee = 0x10000 := rfl
    omega
  exact ⟨simple, S, r, m, chain, leads_medianTime simple_runtime simple_sortLibrary call.jumps
    call.header call.types call.tables call.globals (call.ready.cheaper enough) call.spill chain⟩

/-- assertNoTimeWarp returns in this program. -/
theorem runs_noTimeWarp {n k t t' : Nat} (low : n < 2 ^ 31) (pos : 0 < k) (few : k < 2 ^ 31)
    (small : t < 2 ^ 32) (small' : t' < 2 ^ 32) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory),
      Leads G.p G.lib ⟨btcdRV64NoTimeWarpBase, r, m⟩
        (Returned G ⟨btcdRV64NoTimeWarpBase, r, m⟩ [(r 2 + 8#64, 56)] (4 * G.fee) fun q heap =>
          RuleVerdict G m heap q (if n % k = 0 ∧ t + 600 < t' then some 43 else none)) := by
  obtain ⟨S, r, m, args, call⟩ := exists_call [] (by decide)
    (fun i => if i = 10 then BitVec.ofNat 64 n else if i = 11 then BitVec.ofNat 64 k else
      if i = 13 then BitVec.ofNat 64 (t + epoch) else if i = 16 then BitVec.ofNat 64 (t' + epoch)
      else if i = 17 then localZone else 0#64)
    (spill := 56) (depth := 24 + 112) (calls := 4) (by decide) (by decide) (by decide)
  have get (i : Nat) (lt : 10 ≤ i) (le : i ≤ 17) := args i (by omega) (by omega) (by omega)
  exact ⟨simple, r, m, leads_noTimeWarp simple_runtime call.jumps call.header call.time call.types
    call.tables call.ready call.spill (get 10 (by decide) (by decide)) low
    (get 11 (by decide) (by decide)) pos few (get 12 (by decide) (by decide))
    (get 13 (by decide) (by decide)) small (.inl (get 14 (by decide) (by decide)))
    (get 15 (by decide) (by decide)) (get 16 (by decide) (by decide)) small'
    (get 17 (by decide) (by decide))⟩

/-- findPrevTestNetDifficulty returns in this program. -/
theorem runs_testNetDifficulty (p : PowParams) (usable : Usable p) (h : BlockHeader)
    (l : List BlockHeader) (few : l.length < 4000) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      CtxAt G S (r 10) (r 11) (h :: l) ∧ NetworkAt G S (r 13) p ∧
      Leads G.p G.lib ⟨btcdRV64TestNetDifficultyBase, r, m⟩
        (Returned G ⟨btcdRV64TestNetDifficultyBase, r, m⟩ [(r 2 + 8#64, 32)] 0 fun q _ =>
          bitsOf (q 10) = testNetBits p (h :: l)) := by
  obtain ⟨S, r, m, args, call⟩ := exists_call (chainAndNetwork (h :: l) p)
    (chainAndNetwork_length (by rw [List.length_cons]; omega) usable.limit)
    (fun k => if k = 10 then nodeTable else
      if k = 11 then BitVec.ofNat 64 (0x0f001000 + 256 * l.length) else
      if k = 12 then chainTable else BitVec.ofNat 64 (0x0f001000 + 256 * (l.length + 1)))
    (spill := 32) (depth := 48) (calls := 0) (by decide) (by decide) (by decide)
  have one : r 10 = nodeTable := args 10 (by decide) (by decide) (by decide)
  have two : r 11 = BitVec.ofNat 64 (0x0f001000 + 256 * l.length) :=
    args 11 (by decide) (by decide) (by decide)
  have three : r 12 = chainTable := args 12 (by decide) (by decide) (by decide)
  have four : r 13 = BitVec.ofNat 64 (0x0f001000 + 256 * (l.length + 1)) :=
    args 13 (by decide) (by decide) (by decide)
  obtain ⟨chain, net⟩ := call.holds.both few usable
  rw [← one, ← two] at chain
  rw [← four] at net
  have ready := call.ready.cheaper (cost := 0) (Nat.zero_le _)
  exact ⟨simple, S, r, m, chain, net, leads_testNetDifficulty call.header call.context call.tables
    (ready.shallower (by omega)) call.spill chain three net⟩

/-- calcNextRequiredDifficulty returns in this program. -/
theorem runs_nextDifficulty (p : PowParams) (usable : Usable p) (h : BlockHeader)
    (l : List BlockHeader) (few : l.length < 4000) (time : UInt32) (some : 0 < p.powLimit)
    (bounds : p.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h :: l, (p.deriveTarget x.bits).isSome)
    (fixed : p.noRetargeting = true → ∀ x ∈ h :: l, x.bits = p.powLimitCompact) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      CtxAt G S (r 10) (r 11) (h :: l) ∧ NetworkAt G S (r 16) p ∧
      Leads G.p G.lib ⟨btcdRV64NextDifficultyBase, r, m⟩
        (Returned G ⟨btcdRV64NextDifficultyBase, r, m⟩ [(r 2 + 8#64, 56)] (29 * G.fee + 1088)
          fun q _ => p.getNextWorkRequired l.length (h :: l) time = .some (bitsOf (q 10)) ∧
            q 11 = 0#64 ∧ q 12 = 0#64) := by
  obtain ⟨S, r, m, args, call⟩ := exists_call (chainAndNetwork (h :: l) p)
    (chainAndNetwork_length (by rw [List.length_cons]; omega) usable.limit)
    (fun k => if k = 10 then nodeTable else
      if k = 11 then BitVec.ofNat 64 (0x0f001000 + 256 * l.length) else
      if k = 12 then 0#64 else if k = 13 then BitVec.ofNat 64 (time.toNat + epoch) else
      if k = 15 then chainTable else BitVec.ofNat 64 (0x0f001000 + 256 * (l.length + 1)))
    (spill := 56) (depth := 128 + 368) (calls := 30) (by decide) (by decide) (by decide)
  have one : r 10 = nodeTable := args 10 (by decide) (by decide) (by decide)
  have two : r 11 = BitVec.ofNat 64 (0x0f001000 + 256 * l.length) :=
    args 11 (by decide) (by decide) (by decide)
  have three : r 12 = 0#64 := args 12 (by decide) (by decide) (by decide)
  have four : r 13 = BitVec.ofNat 64 (time.toNat + epoch) :=
    args 13 (by decide) (by decide) (by decide)
  have five : r 15 = chainTable := args 15 (by decide) (by decide) (by decide)
  have six : r 16 = BitVec.ofNat 64 (0x0f001000 + 256 * (l.length + 1)) :=
    args 16 (by decide) (by decide) (by decide)
  obtain ⟨chain, net⟩ := call.holds.both few usable
  rw [← one, ← two] at chain
  rw [← six] at net
  have enough : 29 * simple.fee + 1088 ≤ 30 * simple.fee := by
    have : simple.fee = 0x10000 := rfl
    omega
  exact ⟨simple, S, r, m, chain, net, leads_nextDifficulty simple_runtime simple_bigLibrary
    simple_bigArithmetic call.jumps call.work call.header call.context call.tables call.logTypes
    call.types call.logger (call.ready.cheaper enough) call.spill chain three four five net some
    bounds valid fixed⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
