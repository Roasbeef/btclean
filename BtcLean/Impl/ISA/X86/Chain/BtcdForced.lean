import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdChecker
import BtcLean.Impl.ISA.RV64.Chain.Go.CheckerAt
import BtcLean.Impl.ISA.RV64.Chain.Go.WindowAt
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.ForkAt
import BtcLean.Impl.ISA.X86.Chain.Go.Logger
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic
import BtcLean.Impl.ISA.X86.Chain.LogTypes

/-!
  # Forced soft forks and the length of a period in btcd on x86-64

  A soft fork can be on from a height on, without a vote. The threshold machine asks this
  first. It calls these methods through pointers to the checker.

  Checked claims:
  * `leads_checkerForced`: the answer of `ForceActive` is true exactly if the fork is
    forced for the block.
  * `leads_pointerForced`, `leads_pointerWindow`: the methods behind a pointer give the
    same answers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CheckerAt Given WindowAt)
open BtcLean.Impl.ISA.RV64.Chain (word_zero)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {d b t o f : Word}
  {F : SoftFork} {l : List BlockHeader} {n period threshold : Nat} {g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- `ForceActive` says if the fork is on for the block behind the node at RCX. -/
theorem leads_checkerForced (rt : Runtime G) (code : Linked G.p BtcdDeploymentAMD64.image m)
    (logs : LogTypes S) (logger : Logger G S 0xfc67d0#64 t o f)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 80) (4 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24)) (fork : ForkAt G S (r 0) b F)
    (chain : ChainAt G.base S (r 1) l) :
    Leads G.p G.lib ⟨btcdAMD64CheckerForcedBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CheckerForcedBase, r, g, m, fs⟩ [(r 4 + 8#64, 24)] (4 * G.fee)
        fun q _ => q 0 = if F.Forced l then 1#64 else 0#64) := by
  have flag := rt.flag
  have own : Within S.I (0x9de720#64, 48) := logs.two.own
  have size : readLE S.start 0x9de720#64 8 = 32#64 := logs.two.read 0 8 32 (by decide)
  have shown₃ : Shown (reads G.p) _ _ := logger.shown
  have own₃ := logger.own
  have shown₄ : Shown (reads G.p) _ _ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xfc67d0#64 8 = t := logger.table
  have object : readLE S.start 0xfc67d8#64 8 = o := logger.object
  have method := logger.method
  have canon := logger.canonical
  have shown₁ := fork.shown
  have own₁ := fork.own
  have always := fork.always
  have small := fork.small
  xgo_start 72
  xgo_run
  cases l with
  | nil =>
    have nil : r 1 = 0#64 := chain
    rw [ite_eq_left nil]
    xgo_run
    xgo_return
    exact (ite_eq_right fun forced => forced.1 rfl).symm
  | cons h l =>
  have shown₂ : Shown (reads G.p) _ _ := chain.1.shown
  have own₂ := chain.1.own
  have height := chain.1.height
  have low := chain.1.low
  rw [ite_eq_right chain.1.some]
  xgo_run
  have next : (BitVec.setWidth 32 (BitVec.ofNat 64 l.length) + 1#32).toNat = l.length + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have half : (BitVec.setWidth 32 (BitVec.ofNat 64 F.always)).toNat = F.always := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have zero : BitVec.setWidth 32 (BitVec.ofNat 64 F.always) = 0#32 ↔ F.always = 0 := by
    rw [← BitVec.toNat_inj, half]
    rfl
  rw [next]
  refine leads_branch (fun early => ?_) fun late => ?_
  · xgo_run
    xgo_return
    refine (ite_eq_right fun forced => ?_).symm
    have some := forced.2.1
    have reached := forced.2.2
    rw [ite_eq_right (zero.not.mpr some), half] at early
    rw [List.length_cons] at reached
    omega
  have on : F.always ≠ 0 := fun off => by
    rw [ite_eq_left (zero.mpr off)] at late
    change ¬ l.length + 1 < 4294967295 at late
    omega
  rw [ite_eq_right (zero.not.mpr on), half] at late
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_meet 0x7cdc59 [0, 2] with q₃ heap
  xgo_run
  xgo_call rt.convT32 _ _ _ _ _ with q₄ heap ⟨some₄, held₄, unseen₄, box₄, value₄⟩
  xgo_run
  xgo_meet 0x7cdc8f [0, 7] with q₅ heap
  xgo_run
  xgo_call logger.call _ _ _ _ _ [(q₂ 0, 4), (q₄ 0, 4)] 2 with q₆ heap ⟨⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    interval_cases i
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, readMemory,
      BitVec.add_zero]
    · exact .inl (.number _ 4 (by decide) box₂ (by region))
    · exact .inl (.number _ 4 (by decide) box₄ (by region))
  xgo_run
  xgo_return
  exact (ite_eq_left ⟨List.cons_ne_nil _ _, on, by rw [List.length_cons]; omega⟩).symm

set_option maxRecDepth 65536 in
/-- `ForceActive` through a pointer says if the fork is on for the block behind the node at
RBX. -/
theorem leads_pointerForced (rt : Runtime G) (code : Linked G.p BtcdDeploymentAMD64.image m)
    (logs : LogTypes S) (logger : Logger G S 0xfc67d0#64 t o f)
    (ready : Ready G S r m [] [(r 0, 16)] (G.deep + 120) (4 * G.fee))
    (ask : CheckerAt G.base m (r 0) d b) (fork : ForkAt G S d b F)
    (chain : ChainAt G.base S (r 3) l) :
    Leads G.p G.lib ⟨btcdAMD64PointerForcedBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64PointerForcedBase, r, g, m, fs⟩ [] (4 * G.fee)
        fun q _ => q 0 = if F.Forced l then 1#64 else 0#64) := by
  obtain ⟨some, shown, parameters, chained⟩ := ask
  replace shown : Shown (reads G.p) 8 (r 0, 16) := shown
  xgo_start 32
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xgo_call leads_checkerForced rt with q heap answer
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- `MinerConfirmationWindow` returns the length of a period. -/
theorem leads_pointerWindow (code : Linked G.p BtcdDeploymentAMD64.image m)
    (ready : Ready G S r m [] [(r 0, 16)] (G.deep + 16) 0) (ask : CheckerAt G.base m (r 0) d b)
    (window : WindowAt G.base S b period threshold) :
    Leads G.p G.lib ⟨btcdAMD64PointerWindowBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64PointerWindowBase, r, g, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 period) := by
  obtain ⟨some, shown, -, chain⟩ := ask
  replace shown : Shown (reads G.p) 8 (r 0, 16) := shown
  have shown₁ : Shown (reads G.p) 8 (b + 48#64, 8) := window.shown
  have own₁ := window.own
  have shown₂ : Shown (reads G.p) 8 (readLE S.start (b + 48#64) 8 + 224#64, 8) := window.shown'
  have own₂ := window.own'
  have value := window.blocks
  have small := window.small
  xgo_start 8
  rw [ite_eq_right some]
  xgo_run
  xgo_return
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Chain
