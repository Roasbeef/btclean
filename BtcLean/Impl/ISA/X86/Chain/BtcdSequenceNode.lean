import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import BtcLean.Impl.ISA.X86.Chain.ConnectCode

/-!
  # The ancestor of a block in btcd's calcSequenceLock on x86-64

  Checked claims:
  * `leads_lockAncestor`: the inlined method Ancestor finds the block at a height.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Given skipHeight skipHeight_lt)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {n : Nat} {l : List BlockHeader}
  {f : Flags} {fs : Word}

/-- The code computes the height of the ancestor. -/
theorem skip_bits_swap (low : n < 2 ^ 31) :
    (BitVec.ofNat 32 n &&& BitVec.ofNat 32 n - 1#32) - 1#32 &&&
      (BitVec.ofNat 32 n &&& BitVec.ofNat 32 n - 1#32) = BitVec.ofNat 32 (skipHeight n) := by
  rw [BitVec.and_comm (BitVec.ofNat 32 n), skip_bits low]

set_option maxRecDepth 65536 in
/-- The loop goes from the node at RDX to height `t`. -/
theorem leads_lockAncestor {post : State → Prop} (code : Linked G.p BtcdConnectAMD64.image m)
    (still : Still S.I S.start m) {t : Nat} (chain : ChainAt G.base S (r 2) l) (lt : t < l.length)
    (goal : r 1 = BitVec.ofNat 64 t) (forward : Forward r)
    (next : ∀ q g, ChainAt G.base S (q 0) (l.drop (l.length - 1 - t)) →
      Keeps [4, 5, 14, 46, 47] q r → Forward q → Leads G.p G.lib ⟨0x7a7582#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7a75e2#64, r, f, m, fs⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r f with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown : Shown (reads G.p) 8 (r 2, 120) := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    xgo_run
    rw [ite_eq_right node.some]
    xgo_run
    simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)]
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        rwa [toNat_small32 (by omega), toNat_small32 (by omega)] at this
      xgo_run 898
      refine next _ _ ?_ (by x_keeps) (by x_side)
      simp only [List.length_cons, this, Nat.add_sub_cancel, Nat.sub_self, List.drop_zero, ↓readPut]
      exact chain
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    have behind : rest.drop (rest.length - 1 - t) =
        (head :: rest).drop ((head :: rest).length - 1 - t) := by
      rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
    xgo_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · xgo_run 994
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear => next q g (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal
    xgo_run
    simp only [less_one, narrow_ofNat, less_one_of (show rest.length < 2 ^ 32 by omega),
      skip_bits_swap (show rest.length < 2 ^ 31 by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [toInt_small32 (by omega), toInt_small32 (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      xgo_run 994
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (by x_side) (fun q g done kept clear => next q g ?_ (by x_keeps) clear) rfl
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
    · xgo_run 994
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear => next q g (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal

end BtcLean.Impl.ISA.X86.Chain
