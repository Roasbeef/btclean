import BtcLean.Impl.ISA.RV64.Chain.BtcdStep

/-!
  # The way back to an earlier block in btcd on RV64

  `thresholdState` goes from a node to the ancestor at a given height. The compiler has put
  the code of the method `Ancestor` into the function twice. Each loop follows the pointer to
  an older ancestor if this does not go too far, and otherwise the pointer to the parent.

  Checked claims:
  * `leads_lastPeriod`: the first loop finds the last block of the last full period.
  * `leads_priorPeriod`: the second loop finds the last block of the period before.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}

set_option maxRecDepth 65536 in
/-- The loop goes from the node at X5 to the height `t`. -/
theorem leads_lastPeriod {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdDeploymentRV64.image m) (still : Still S.I S.start m) {t : Nat}
    (chain : ChainAt G S (r 5) l) (lt : t < l.length) (goal : r 7 = BitVec.ofNat 64 t)
    (next : ∀ q, q 5 = back S (r 5) (l.length - 1 - t) → Keeps [1, 2, 10, 27] q r →
      Leads G.p G.lib ⟨0x2f1b0e#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2f1d7a#64, r, m⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    rw [step] at next
    go_run
    rw [ite_eq_right node.some]
    go_run
    rw [height_signed (by omega)] at *
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        simp only [BitVec.toNat_ofNat] at this
        omega
      refine next _ ?_ (by rv_keeps)
      simp only [this, Nat.sub_self, back, ↓readPut]
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have parent (q : Nat → Word) (done : q 5 = back S (readLE S.start (r 5) 8)
        (rest.length - 1 - t)) : q 5 = back S (r 5) (rest.length - t) := by
      rw [done, show rest.length - t = rest.length - 1 - t + 1 by omega, back]
    go_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · go_run 794
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q (parent q ?_) (by rv_keeps)) rfl
      · exact up
      · exact goal
      · exact done
    go_run
    rw [BitVec.and_comm (BitVec.ofNat 64 rest.length) (_ + _), skip_word (by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [count_le (by omega) (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      go_run 794
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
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
    · go_run 794
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q (parent q ?_) (by rv_keeps)) rfl
      · exact up
      · exact goal
      · exact done

set_option maxRecDepth 65536 in
/-- The loop goes from the node at X15 to the height `t`. -/
theorem leads_priorPeriod {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdDeploymentRV64.image m) (still : Still S.I S.start m) {t : Nat}
    (chain : ChainAt G S (r 15) l) (lt : t < l.length) (goal : r 8 = BitVec.ofNat 64 t)
    (next : ∀ q, q 15 = back S (r 15) (l.length - 1 - t) → Keeps [1, 2, 5, 6, 9, 11, 14, 27] q r →
      Leads G.p G.lib ⟨0x2f1b1c#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2f1c16#64, r, m⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    rw [step] at next
    go_run
    rw [ite_eq_right node.some]
    go_run
    rw [height_signed (by omega)] at *
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        simp only [BitVec.toNat_ofNat] at this
        omega
      refine next _ ?_ (by rv_keeps)
      simp only [this, Nat.sub_self, back, ↓readPut]
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have parent (q : Nat → Word) (done : q 15 = back S (readLE S.start (r 15) 8)
        (rest.length - 1 - t)) : q 15 = back S (r 15) (rest.length - t) := by
      rw [done, show rest.length - t = rest.length - 1 - t + 1 by omega, back]
    go_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · go_run 438
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q (parent q ?_) (by rv_keeps)) rfl
      · exact up
      · exact goal
      · exact done
    go_run
    rw [BitVec.and_comm (BitVec.ofNat 64 rest.length) (_ + _), skip_word (by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [count_le (by omega) (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      go_run 438
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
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
    · go_run 438
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q (parent q ?_) (by rv_keeps)) rfl
      · exact up
      · exact goal
      · exact done

end BtcLean.Impl.ISA.RV64.Chain
