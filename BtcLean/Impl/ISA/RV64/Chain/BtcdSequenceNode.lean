import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode

/-!
  # The ancestor of a block in btcd's calcSequenceLock on RV64

  Checked claims:
  * `leads_lockAncestor`: the inlined method Ancestor finds the block at a height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}

/-- The code computes the height of the ancestor. -/
theorem skip_word_swap {n : Nat} (low : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 n + 18446744073709551615#64) &&&
        ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 n + 18446744073709551615#64) +
          18446744073709551615#64))) = BitVec.ofNat 64 (skipHeight n) := by
  rw [← skip_word low, BitVec.and_comm (BitVec.ofNat 64 n), BitVec.and_comm]

set_option maxRecDepth 65536 in
/-- The loop goes from the node at X6 to height `t`. -/
theorem leads_lockAncestor {post : State → Prop} (code : Linked G.p BtcdConnectRV64.image m)
    (still : Still S.I S.start m) {t : Nat} (chain : ChainAt G S (r 6) l) (lt : t < l.length)
    (goal : r 5 = BitVec.ofNat 64 t)
    (next : ∀ q, ChainAt G S (q 5) (l.drop (l.length - 1 - t)) →
      Keeps [1, 2, 10, 27] q r → Leads G.p G.lib ⟨0x2dea7a#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2dead4#64, r, m⟩ post := by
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
    go_run
    rw [ite_eq_right node.some]
    go_run
    rw [height_signed (by omega)] at *
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        simp only [BitVec.toNat_ofNat] at this
        omega
      go_run 0x2e2
      refine next _ ?_ (by rv_keeps)
      simp only [List.length_cons, this, Nat.add_sub_cancel, Nat.sub_self, List.drop_zero, ↓readPut]
      exact chain
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    go_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · go_run 0x33c
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · exact up
      · exact goal
      · rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
        exact done
    go_run
    rw [skip_word_swap (by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [count_le (by omega) (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      go_run 0x33c
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · rw [← len, List.length_drop]
        simp only [List.length_cons]
        omega
      · exact there
      · rw [List.length_drop, List.length_cons]
        omega
      · exact goal
      · rw [List.length_drop, List.drop_drop, List.length_cons] at done
        rw [step]
        convert done using 2
        omega
    · go_run 0x33c
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · exact up
      · exact goal
      · rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
        exact done

end BtcLean.Impl.ISA.RV64.Chain
