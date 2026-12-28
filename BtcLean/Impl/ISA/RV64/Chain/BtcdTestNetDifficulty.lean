import BtcLean.Consensus.Pow.Retarget
import BtcLean.Impl.ISA.RV64.Chain.BtcdNetwork
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BtcdTimeWarp
import BtcLean.Impl.ISA.RV64.Chain.CompactWord
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # findPrevTestNetDifficulty in btcd on RV64

  On a test network a late block may have the lowest difficulty. The next block
  on time has the difficulty of the last block that did not use this rule. The
  function looks for it from the end of the chain to the start of the period.

  Checked claims:
  * `testNetBits_stop`, `testNetBits_step`: the search follows
    `minDifficultyWalk`.
  * `leads_testNetDifficulty`: the function returns `testNetBits`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m heap : Memory} {p : PowParams}
  {l : List BlockHeader} {h : BlockHeader}

/-- The bits that findPrevTestNetDifficulty returns. -/
def testNetBits (p : PowParams) : List BlockHeader → UInt32
  | [] => p.powLimitCompact
  | h :: l => (p.minDifficultyWalk l.length h l).getD p.powLimitCompact

/-- The search stops at a block with its own difficulty. -/
theorem testNetBits_stop (stop : l.length % p.interval = 0 ∨ h.bits ≠ p.powLimitCompact) :
    testNetBits p (h :: l) = h.bits := by
  have no : ¬(l.length % p.interval ≠ 0 ∧ h.bits = p.powLimitCompact) := by tauto
  cases l with
  | nil =>
    rw [List.length_nil] at no
    rw [testNetBits, List.length_nil, PowParams.minDifficultyWalk, ite_eq_right no]
    rfl
  | cons h' l =>
    rw [testNetBits, PowParams.minDifficultyWalk, ite_eq_right no]
    rfl

/-- The code compares two targets through their difference. -/
theorem sameBits_word (x y : UInt32) :
    ((if (BitVec.ofNat 64 x.toNat <<< 32 >>> 32 - BitVec.ofNat 64 y.toNat).toNat < 1 then 1#64
      else 0#64) &&& 255#64 = 0#64) ↔ x ≠ y := by
  have one := x.toNat_lt
  have two := y.toNat_lt
  have low : BitVec.ofNat 64 x.toNat <<< 32 >>> 32 = BitVec.ofNat 64 x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [low]
  by_cases same : x = y
  · subst same
    simp
  · have : x.toNat ≠ y.toNat := fun eq => same (UInt32.toNat_inj.mp eq)
    rw [ite_eq_right]
    · simp [same]
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega

/-- The search goes on behind a block with the lowest difficulty. -/
theorem testNetBits_step (go : l.length % p.interval ≠ 0 ∧ h.bits = p.powLimitCompact) :
    testNetBits p (h :: l) = testNetBits p l := by
  cases l with
  | nil =>
    rw [List.length_nil] at go
    change (p.minDifficultyWalk 0 h []).getD p.powLimitCompact = p.powLimitCompact
    rw [PowParams.minDifficultyWalk, ite_eq_left go]
    rfl
  | cons h' l =>
    rw [testNetBits, PowParams.minDifficultyWalk, ite_eq_left go]
    rfl

set_option maxRecDepth 65536 in
/-- The loop goes to the parent while the block has the lowest difficulty. -/
private theorem leads_walk {u : Nat → Word} {t a : Word}
    (code : Linked G.p BtcdHeaderRV64.image heap) (context : Linked G.p BtcdContextRV64.image heap)
    (tables : BtcdTables G S) (net : NetworkAt G S (r 13) p) (at_ : r 12 = chainTable)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 32)], 0, m⟩ (r 2 + 18446744073709551568#64) 0
      [(r 2 + 18446744073709551568#64, 48), (r 2 + 8#64, 32)]
      [(r 2 + 18446744073709551568#64, 48), (r 2 + 8#64, 32)] [] 0 heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551568#64, 48))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (link : (r 1).toNat % 2 = 0)
    (thread' : r 27 = G.thread)
    (top : u 2 = r 2 + 18446744073709551568#64) (thread : u 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551568#64) 8 = r 1)
    (slot : readLE heap (r 2 + 24#64) 8 = r 12) (slot' : readLE heap (r 2 + 32#64) 8 = r 13)
    (one : u 10 = t) (two : u 11 = a) (three : u 12 = r 12) (four : u 13 = r 13)
    (chain : CtxAt G S t a l) :
    Leads G.p G.lib ⟨0x2ebaaa#64, u, heap⟩
      (Returned G ⟨btcdRV64TestNetDifficultyBase, r, m⟩ [(r 2 + 8#64, 32)] 0 fun q _ =>
        bitsOf (q 10) = testNetBits p l) := by
  have shown : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
  have own : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0x5edb40#64 8 = 0x2dd208#64 :=
    tables.blockNode.constant.read 24 8 0x2dd208 (by decide)
  have nodeHeight : readLE S.start 0x5edb48#64 8 = 0x2dd1f8#64 :=
    tables.blockNode.constant.read 32 8 0x2dd1f8 (by decide)
  have nodeParent : readLE S.start 0x5edb50#64 8 = 0x2dd228#64 :=
    tables.blockNode.constant.read 40 8 0x2dd228 (by decide)
  have shown' : Shown G.p.readable 8 (0x5ee548#64, 72) := tables.chain.shown
  have own' : Within S.I (0x5ee548#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0x5ee560#64 8 = 0x2fc9a0#64 :=
    tables.chain.constant.read 24 8 0x2fc9a0 (by decide)
  have params : readLE S.start 0x5ee568#64 8 = 0x2fc990#64 :=
    tables.chain.constant.read 32 8 0x2fc990 (by decide)
  have shown₁ := net.shown
  have own₁ := net.own
  have field₁ := net.field
  have blocks := net.interval
  have least := net.some
  have most := net.few
  have table := net.params
  generalize ptr : readLE S.start (r 13 + 48#64) 8 = q at table
  have shown₂ := table.shown
  have own₂ := table.own
  have limitBits := table.bits
  rw [at_] at slot three
  induction l generalizing u heap t a with
  | nil =>
    have still := now.world.still
    have skirts := now.skirts
    obtain ⟨-, zero⟩ := chain
    rw [ite_eq_left rfl] at zero
    subst zero
    go_run
    go_run
    go_return
    exact bitsOf_ofNat _
  | cons h l ih =>
    have still := now.world.still
    have skirts := now.skirts
    obtain ⟨chain, eq⟩ := chain
    rw [ite_eq_right (by cases ·)] at eq
    subst eq
    have shown₃ := chain.1.shown
    have own₃ := chain.1.own
    have height := chain.1.height
    have low := chain.1.low
    have bits := chain.1.bits
    have few : l.length < 2 ^ 31 := by omega
    go_run
    rw [height_signed few]
    go_run
    rw [height_signed most]
    go_run
    rw [height_signed most, ite_eq_right (count_ne_zero (by omega) least)]
    go_run
    rw [remainder_word few least most]
    by_cases first : l.length % p.interval = 0
    · rw [first, ite_eq_left rfl]
      go_run
      go_run
      go_run
      go_return
      rw [testNetBits_stop (.inl first)]
      exact bitsOf_ofNat _
    · have less := Nat.mod_lt l.length least
      rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      go_run
      go_run
      go_run
      by_cases same : h.bits = p.powLimitCompact
      · rw [testNetBits_step ⟨first, same⟩, ite_eq_right fun no => (sameBits_word _ _).mp no same]
        go_run
        go_call leads_nodeParent code with q heap up
        go_run 66
        refine ih (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ up
        · go_state
        all_goals simp only [↓readPut, readMemory]
      · rw [ite_eq_left ((sameBits_word _ _).mpr same), testNetBits_stop (.inr same)]
        go_run
        go_run
        go_run
        go_return
        exact bitsOf_ofNat _

set_option maxRecDepth 65536 in
/-- findPrevTestNetDifficulty gets the last block of a chain. -/
theorem leads_testNetDifficulty (code : Linked G.p BtcdHeaderRV64.image m)
    (context : Linked G.p BtcdContextRV64.image m) (tables : BtcdTables G S)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] [] (0 + 48) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (chain : CtxAt G S (r 10) (r 11) l) (at_ : r 12 = chainTable)
    (net : NetworkAt G S (r 13) p) :
    Leads G.p G.lib ⟨btcdRV64TestNetDifficultyBase, r, m⟩
      (Returned G ⟨btcdRV64TestNetDifficultyBase, r, m⟩ [(r 2 + 8#64, 32)] 0 fun q _ =>
        bitsOf (q 10) = testNetBits p l) := by
  go_start 48
  go_run 66
  refine leads_walk code context tables net at_ ?_ frame spill link thread ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ chain
  · go_state
  all_goals simp only [↓readPut, readMemory]
  all_goals exact at_.symm

end BtcLean.Impl.ISA.RV64.Chain
