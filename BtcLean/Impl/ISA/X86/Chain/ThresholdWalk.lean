import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdNode

/-!
  # The walks to an earlier block in `thresholdState` on x86-64

  The compiler puts the loop of `Ancestor` into `thresholdState` twice. It follows the
  parents and the pointers to earlier ancestors down to a height.

  Checked claims:
  * `leads_startWalk`: the walk before the first loop finds the block at the height in RSI.
  * `leads_backWalk`: the walk inside the first loop finds the block at the height in R8.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt skipHeight skipHeight_lt Given back back_add)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}
  {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop at 0x7c01b6 goes from the node at RCX to the height in RSI. -/
theorem leads_startWalk {post : State → Prop}
    (code : Linked G.p BtcdDeploymentAMD64.image m) (still : Still S.I S.start m) {t : Nat}
    (chain : ChainAt G.base S (r 1) l) (lt : t < l.length) (goal : r 6 = BitVec.ofNat 64 t)
    (forward : Forward r)
    (next : ∀ q g, q 1 = back S (r 1) (l.length - 1 - t) →
      ChainAt G.base S (q 1) (l.drop (l.length - 1 - t)) →
      Keeps [0, 3, 4, 5, 6, 7, 14, 46, 47] q r → Forward q →
      Leads G.p G.lib ⟨0x7c01ea#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c01b6#64, r, f, m, fs⟩ post := by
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
    have goal' := goal
    xgo_run
    rw [ite_eq_right node.some]
    xgo_run
    simp only [goal, narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)]
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        rwa [toNat_small32 (by omega), toNat_small32 (by omega)] at this
      refine next _ _ ?_ ?_ (by x_keeps) (by x_side)
      all_goals simp only [List.length_cons, this, Nat.add_sub_cancel, Nat.sub_self, List.drop_zero,
        back, ↓readPut]
      exact chain
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    have behind : rest.drop (rest.length - 1 - t) =
        (head :: rest).drop ((head :: rest).length - 1 - t) := by
      rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
    have parent (q : Nat → Word)
        (done : q 1 = back S (readLE S.start (r 1) 8) (rest.length - 1 - t)) :
        q 1 = back S (r 1) ((head :: rest).length - 1 - t) := by
      rw [done, step, show rest.length - t = rest.length - 1 - t + 1 by omega, back]
    xgo_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · xgo_run 1014
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g at_q done kept clear => next q g (parent q (by simpa only [↓readPut] using at_q))
          (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal
    xgo_run
    have bits : (BitVec.ofNat 32 rest.length - 1#32 &&& BitVec.ofNat 32 rest.length) &&&
        ((BitVec.ofNat 32 rest.length - 1#32 &&& BitVec.ofNat 32 rest.length) - 1#32) =
        BitVec.ofNat 32 (skipHeight rest.length) := by
      rw [BitVec.and_comm, skip_bits (show rest.length < 2 ^ 31 by omega)]
    simp only [goal, less_one, narrow_ofNat, less_one_of (show rest.length < 2 ^ 32 by omega),
      bits]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [toInt_small32 (by omega), toInt_small32 (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      xgo_run 1014
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (by x_side) (fun q g at_q done kept clear => next q g ?_ ?_ (by x_keeps) clear) rfl
      · rw [← len, List.length_drop]
        simp only [List.length_cons]
        omega
      · exact there
      · rw [List.length_drop, List.length_cons]
        omega
      · exact goal
      · simp only [↓readPut] at at_q
        rw [at_q, ← back_add]
        congr 1
        rw [List.length_drop, List.length_cons]
        omega
      · rw [List.length_drop, List.drop_drop, List.length_cons] at done
        rw [step]
        convert done using 2
        omega
    · xgo_run 1014
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g at_q done kept clear => next q g (parent q (by simpa only [↓readPut] using at_q))
          (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal

set_option maxRecDepth 65536 in
/-- The loop at 0x7bffe0 goes from the node at R9 to the height in R8. -/
theorem leads_backWalk {post : State → Prop}
    (code : Linked G.p BtcdDeploymentAMD64.image m) (still : Still S.I S.start m) {t : Nat}
    (chain : ChainAt G.base S (r 9) l) (lt : t < l.length) (goal : r 8 = BitVec.ofNat 64 t)
    (forward : Forward r)
    (next : ∀ q g, q 9 = back S (r 9) (l.length - 1 - t) →
      ChainAt G.base S (q 9) (l.drop (l.length - 1 - t)) →
      Keeps [0, 1, 2, 3, 4, 5, 6, 7, 14, 46, 47] q r → Forward q →
      Leads G.p G.lib ⟨0x7bfe9c#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7bffe0#64, r, f, m, fs⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r f with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown : Shown (reads G.p) 8 (r 9, 120) := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    have goal' := goal
    xgo_run
    rw [ite_eq_right node.some]
    xgo_run
    simp only [goal, narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)]
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        rwa [toNat_small32 (by omega), toNat_small32 (by omega)] at this
      refine next _ _ ?_ ?_ (by x_keeps) (by x_side)
      all_goals simp only [List.length_cons, this, Nat.add_sub_cancel, Nat.sub_self, List.drop_zero,
        back, ↓readPut]
      exact chain
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    have behind : rest.drop (rest.length - 1 - t) =
        (head :: rest).drop ((head :: rest).length - 1 - t) := by
      rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
    have parent (q : Nat → Word)
        (done : q 9 = back S (readLE S.start (r 9) 8) (rest.length - 1 - t)) :
        q 9 = back S (r 9) ((head :: rest).length - 1 - t) := by
      rw [done, step, show rest.length - t = rest.length - 1 - t + 1 by omega, back]
    xgo_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · xgo_run 544
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g at_q done kept clear => next q g (parent q (by simpa only [↓readPut] using at_q))
          (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal
    xgo_run
    have bits : (BitVec.ofNat 32 rest.length - 1#32 &&& BitVec.ofNat 32 rest.length) &&&
        ((BitVec.ofNat 32 rest.length - 1#32 &&& BitVec.ofNat 32 rest.length) - 1#32) =
        BitVec.ofNat 32 (skipHeight rest.length) := by
      rw [BitVec.and_comm, skip_bits (show rest.length < 2 ^ 31 by omega)]
    simp only [goal, less_one, narrow_ofNat, less_one_of (show rest.length < 2 ^ 32 by omega),
      bits]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [toInt_small32 (by omega), toInt_small32 (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      xgo_run 544
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (by x_side) (fun q g at_q done kept clear => next q g ?_ ?_ (by x_keeps) clear) rfl
      · rw [← len, List.length_drop]
        simp only [List.length_cons]
        omega
      · exact there
      · rw [List.length_drop, List.length_cons]
        omega
      · exact goal
      · simp only [↓readPut] at at_q
        rw [at_q, ← back_add]
        congr 1
        rw [List.length_drop, List.length_cons]
        omega
      · rw [List.length_drop, List.drop_drop, List.length_cons] at done
        rw [step]
        convert done using 2
        omega
    · xgo_run 544
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g at_q done kept clear => next q g (parent q (by simpa only [↓readPut] using at_q))
          (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal

end BtcLean.Impl.ISA.X86.Chain
