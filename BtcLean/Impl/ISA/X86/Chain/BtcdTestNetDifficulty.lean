import BtcLean.Consensus.Pow.Retarget
import BtcLean.Impl.ISA.X86.Chain.BtcdNetwork
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTimeWarp
import BtcLean.Impl.ISA.RV64.Chain.BtcdTestNetDifficulty
import BtcLean.Impl.ISA.RV64.Chain.CompactWord
import BtcLean.Impl.ISA.X86.Chain.Go.Divisor
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # findPrevTestNetDifficulty in btcd on x86-64

  On a test network a late block may have the lowest difficulty. The next block
  on time has the difficulty of the last block that did not use this rule. The
  function looks for it from the end of the chain to the start of the period.

  Checked claims:
  * `leads_testNetDifficulty`: the function returns `testNetBits`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given NetworkAt Now count_ne_zero)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m heap : Memory} {p : PowParams}
  {f g : Flags} {fs : Word}
  {l : List BlockHeader} {h : BlockHeader}

/-- The code keeps the result of the comparison in a byte of a register. -/
private theorem same_word (old : Word) {x y : UInt32} :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (blend 8 old
      (if BitVec.setWidth 32 (BitVec.ofNat 64 y.toNat) =
          BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat) then 1#8 else 0#8)))) = 0#8 ↔ x ≠ y := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    blend_read_8, narrow_ofNat, narrow_ofNat]
  by_cases same : x = y
  · subst same
    simp
  · rw [ite_eq_right]
    · simp [same]
    · intro eq
      have := congrArg BitVec.toNat eq
      rw [toNat_small32 y.toNat_lt, toNat_small32 x.toNat_lt] at this
      exact same (UInt32.toNat_inj.mp this.symm)

set_option maxRecDepth 65536 in
/-- The loop goes to the parent while the block has the lowest difficulty. -/
private theorem leads_walk {u : Nat → Word} {t a : Word}
    (code : Linked G.p BtcdHeaderAMD64.image heap)
      (context : Linked G.p BtcdContextAMD64.image heap)
    (tables : BtcdTables G S) (net : NetworkAt G.base S (r 7) p) (at_ : r 1 = chainTable)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] [] (0 + 48) 0)
    (mid : Midway G 40 r m u heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 32)], 0, m⟩ (r 4 + 18446744073709551568#64) 0
      [(r 4 + 18446744073709551568#64, 48), (r 4 + 8#64, 32)]
      [(r 4 + 18446744073709551568#64, 48), (r 4 + 8#64, 32), (r 4, 8)] [] 0 heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32))
    (slot : readLE heap (r 4 + 24#64) 8 = r 1) (slot' : readLE heap (r 4 + 32#64) 8 = r 7)
    (one : u 0 = t) (two : u 3 = a) (three : u 1 = r 1) (four : u 7 = r 7)
    (chain : CtxAt G S t a l) :
    Leads G.p G.lib ⟨0x7b353b#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64TestNetDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 32)] 0 fun q _ =>
        bitsOf (q 0) = testNetBits p l) := by
  have shown : Shown (reads G.p) 8 (0xb04ee0#64, 64) := tables.blockNode.shown
  have own : Within S.I (0xb04ee0#64, 64) := tables.blockNode.constant.own
  have nodeBits : readLE S.start 0xb04ef8#64 8 = 0x7a2720#64 :=
    tables.blockNode.constant.read 24 8 0x7a2720 (by decide)
  have nodeHeight : readLE S.start 0xb04f00#64 8 = 0x7a2700#64 :=
    tables.blockNode.constant.read 32 8 0x7a2700 (by decide)
  have nodeParent : readLE S.start 0xb04f08#64 8 = 0x7a2760#64 :=
    tables.blockNode.constant.read 40 8 0x7a2760 (by decide)
  have shown' : Shown (reads G.p) 8 (0xb06c30#64, 72) := tables.chain.shown
  have own' : Within S.I (0xb06c30#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0xb06c48#64 8 = 0x7c5ee0#64 :=
    tables.chain.constant.read 24 8 0x7c5ee0 (by decide)
  have params : readLE S.start 0xb06c50#64 8 = 0x7c5ec0#64 :=
    tables.chain.constant.read 32 8 0x7c5ec0 (by decide)
  have shown₁ : Shown (reads G.p) _ _ := net.shown
  have own₁ := net.own
  have field₁ := net.field
  have blocks := net.interval
  have least := net.some
  have most := net.few
  have table := net.params
  generalize ptr : readLE S.start (r 7 + 48#64) 8 = q at table
  have shown₂ : Shown (reads G.p) _ _ := table.shown
  have own₂ := table.own
  have limitBits := table.bits
  rw [at_] at slot three
  induction l generalizing u heap t a g with
  | nil =>
    xgo_resume 40
    obtain ⟨-, zero⟩ := chain
    rw [ite_eq_left rfl] at zero
    subst zero
    xgo_run
    xgo_run
    xgo_run
    rw [narrow_ofNat, wide_small (UInt32.toNat_lt _)]
    xgo_return
    exact bitsOf_ofNat _
  | cons h l ih =>
    xgo_resume 40
    obtain ⟨chain, eq⟩ := chain
    rw [ite_eq_right (by cases ·)] at eq
    subst eq
    have shown₃ : Shown (reads G.p) _ _ := chain.1.shown
    have own₃ := chain.1.own
    have height := chain.1.height
    have low := chain.1.low
    have bits := chain.1.bits
    have few : l.length < 2 ^ 31 := by omega
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    xgo_run
    simp only [narrow_ofNat, wide_small (show l.length < 2 ^ 32 by omega)] at code context ⊢
    rw [ite_eq_right (divisor_some most least)]
    xgo_run
    rw [ite_eq_right (divisor_plain most)]
    xgo_run
    all_goals try simp only [narrow_ofNat, narrow_wide]
    on_goal 2 => exact .inr (divisor_plain most)
    on_goal 2 => exact divisor_some most least
    rw [srem_small few most least]
    by_cases first : l.length % p.interval = 0
    · rw [first, ite_eq_left rfl]
      xgo_run
      xgo_run
      xgo_run
      xgo_run
      xgo_run
      xgo_return
      rw [testNetBits_stop (.inl first)]
      rw [narrow_ofNat, wide_small (UInt32.toNat_lt _)]
      exact bitsOf_ofNat _
    · have less := Nat.mod_lt l.length least
      rw [ite_eq_right (divisor_some (by omega) (by omega))]
      xgo_run
      xgo_run
      xgo_run
      xgo_run
      xgo_run
      by_cases same : h.bits = p.powLimitCompact
      · rw [testNetBits_step ⟨first, same⟩, ite_eq_right fun no => (same_word _).mp no same]
        xgo_run
        xgo_call leads_nodeParent code with q heap up
        xgo_run 59
        refine ih (by assumption) (by assumption) ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ up
        · xgo_midway
        · go_state
        all_goals simp only [↓readPut, readMemory]
      · rw [testNetBits_stop (.inr same), ite_eq_left ((same_word _).mpr same)]
        xgo_run
        xgo_run
        xgo_run
        xgo_run
        xgo_run
        xgo_return
        rw [narrow_ofNat, wide_small (UInt32.toNat_lt _)]
        exact bitsOf_ofNat _

set_option maxRecDepth 65536 in
/-- findPrevTestNetDifficulty gets the last block of a chain. -/
theorem leads_testNetDifficulty (code : Linked G.p BtcdHeaderAMD64.image m)
    (context : Linked G.p BtcdContextAMD64.image m) (tables : BtcdTables G S)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] [] (0 + 48) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32))
    (chain : CtxAt G S (r 0) (r 3) l) (at_ : r 1 = chainTable)
    (net : NetworkAt G.base S (r 7) p) :
    Leads G.p G.lib ⟨btcdAMD64TestNetDifficultyBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TestNetDifficultyBase, r, f, m, fs⟩ [(r 4 + 8#64, 32)] 0 fun q _ =>
        bitsOf (q 0) = testNetBits p l) := by
  xgo_start 40
  xgo_run 59
  refine leads_walk code context tables net at_ ready ?_ ?_ spill ?_ ?_ ?_ ?_ ?_ ?_ chain
  · xgo_midway
  · go_state
  all_goals simp only [↓readPut, readMemory]
  all_goals exact at_.symm

end BtcLean.Impl.ISA.X86.Chain
