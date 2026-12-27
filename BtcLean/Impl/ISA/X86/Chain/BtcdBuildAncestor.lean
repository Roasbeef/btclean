import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # The pointer to an older ancestor of a block node in btcd on x86-64

  A node points to its parent and to one older ancestor. buildAncestor finds
  this ancestor from the parent and stores the pointer.

  Checked claims:
  * `leads_findAncestor`: the loop finds the block at any height.
  * `leads_buildAncestor`: the node then points to the ancestor at the height
    `skipHeight n`, where `n` is its own height.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (ChainAt Given back back_add skipHeight skipHeight_lt)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}
  {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop goes from the node at RCX to height `t`. -/
theorem leads_findAncestor {post : State → Prop} (code : Linked G.p BtcdHeaderAMD64.image m)
    (still : Still S.I S.start m) {t : Nat} (chain : ChainAt G.base S (r 1) l) (lt : t < l.length)
    (goal : r 3 = BitVec.ofNat 64 t) (forward : Forward r)
    (next : ∀ q g, q 1 = back S (r 1) (l.length - 1 - t) → Keeps [0, 4, 5, 14, 46, 47] q r →
      Forward q → Leads G.p G.lib ⟨0x7a2690#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7a26b5#64, r, f, m, fs⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r f with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown : Shown (reads G.p) 8 (r 1, 120) := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    rw [step] at next
    xgo_run
    rw [ite_eq_right node.some]
    xgo_run
    simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)]
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        rwa [toNat_small32 (by omega), toNat_small32 (by omega)] at this
      refine next _ _ ?_ (by x_keeps) (by x_side)
      simp only [this, Nat.sub_self, back, ↓readPut]
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have parent (q : Nat → Word) (done : q 1 = back S (readLE S.start (r 1) 8)
        (rest.length - 1 - t)) : q 1 = back S (r 1) (rest.length - t) := by
      rw [done, show rest.length - t = rest.length - 1 - t + 1 by omega, back]
    xgo_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · xgo_run 85
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear => next q g (parent q ?_) (by x_keeps) clear) rfl
      · exact up
      · exact goal
      · exact done
    xgo_run
    simp only [less_one, narrow_ofNat, less_one_of (show rest.length < 2 ^ 32 by omega)]
    rw [BitVec.and_comm (_ &&& _) (_ - _), skip_bits (show rest.length < 2 ^ 31 by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [toInt_small32 (by omega), toInt_small32 (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      xgo_run 85
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (by x_side) (fun q g done kept clear => next q g ?_ (by x_keeps) clear) rfl
      · rw [← len, List.length_drop]
        simp only [List.length_cons]
        omega
      · exact there
      · rw [List.length_drop, List.length_cons]
        omega
      · exact goal
      · rw [List.length_drop, List.length_cons] at done
        refine done.trans ?_
        simp only [↓readPut]
        rw [← back_add]
        congr 1
        omega
    · xgo_run 85
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear => next q g (parent q ?_) (by x_keeps) clear) rfl
      · exact up
      · exact goal
      · exact done

set_option maxRecDepth 65536 in
/-- The node at RAX points to a parent and has a height. The function stores the
pointer to the older ancestor. -/
theorem leads_buildAncestor (rt : Runtime G) (code : Linked G.p BtcdHeaderAMD64.image m)
    (ready : Ready G S r m [(r 0 + 8#64, 8)] [(r 0, 8), (r 0 + 56#64, 4)] (G.deep + 16) 0)
    (shown : Shown (reads G.p) 8 (r 0, 8)) (shown' : Shown (reads G.p) 4 (r 0 + 56#64, 4))
    (own : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 8))
    (parent : ChainAt G.base S (readLE m (r 0) 8) l)
    (height : readLE m (r 0 + 56#64) 4 = BitVec.ofNat 64 l.length) (some : l ≠ [])
    (low : l.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64NodeBuildAncestorBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NodeBuildAncestorBase, r, f, m, fs⟩ [(r 0 + 8#64, 8)] 0 fun _ heap =>
        readLE heap (r 0 + 8#64) 8 =
          back S (readLE m (r 0) 8) (l.length - 1 - skipHeight l.length)) := by
  obtain _ | ⟨head, rest⟩ := l
  · exact absurd rfl some
  have pos : 0 < (head :: rest).length := by simp
  have less := skipHeight_lt pos
  have flag := rt.flag
  have own₁ := parent.1.own
  have shown₁ : Shown (reads G.p) _ _ := parent.1.shown
  have height₁ := parent.1.height
  have low₁ := parent.1.low
  xgo_start 8
  xgo_run
  rw [ite_eq_right parent.1.some]
  xgo_run
  have few : (head :: rest).length < 2 ^ 32 := by omega
  simp only [less_one, narrow_ofNat, wide_small few, less_one_of few]
  rw [BitVec.and_comm (_ &&& _) (_ - _), skip_bits low,
    ite_eq_right (by rw [toInt_small32 (by omega)]; omega)]
  rw [List.length_cons] at less ⊢
  xgo_run
  simp only [narrow_ofNat]
  rw [toInt_small32 (by omega), toInt_small32 (by omega), ite_eq_left (by omega)]
  refine leads_findAncestor code (now.stores (by region)).world.still (l := head :: rest) parent
    (t := skipHeight (rest.length + 1)) (by rw [List.length_cons]; omega) ?_ (by x_side)
    fun q g found kept clear' => ?_
  · exact wide_small (by omega)
  simp only [↓readPut] at found
  have q0 : q 0 = r 0 := by rw [kept 0 (by simp)]; simp only [↓readPut]
  have q4 : q 4 = r 4 + 18446744073709551608#64 := by rw [kept 4 (by simp)]; simp only [↓readPut]
  have q5 : q 5 = r 4 + 18446744073709551608#64 := by rw [kept 5 (by simp)]; simp only [↓readPut]
  have q14 : q 14 = G.thread := by rw [kept 14 (by simp)]; simp only [↓readPut]
  have q46 : q 46 = 0#64 := by rw [kept 46 (by simp)]; simp only [↓readPut, *]
  have q47 : q 47 = 0#64 := by rw [kept 47 (by simp)]; simp only [↓readPut, *]
  xgo_run
  xgo_meet 0x7a26ac [0, 1] with v heap
  xgo_run
  xgo_return
  exact read_eight ..

end BtcLean.Impl.ISA.X86.Chain
