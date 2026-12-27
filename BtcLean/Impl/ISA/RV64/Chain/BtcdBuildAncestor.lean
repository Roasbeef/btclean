import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The pointer to an older ancestor of a block node in btcd on RV64

  A node points to its parent and to one older ancestor. buildAncestor finds
  this ancestor from the parent and stores the pointer.

  Checked claims:
  * `leads_findAncestor`: the loop finds the block at any height.
  * `leads_buildAncestor`: the node then points to the ancestor at the height
    `skipHeight n`, where `n` is its own height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}

/-- Two walks along the parents make one walk. -/
theorem back_add (a : Word) (j k : Nat) : back S a (j + k) = back S (back S a j) k := by
  induction j generalizing a with
  | zero => rw [Nat.zero_add, back]
  | succ j ih => rw [Nat.add_right_comm, back, back, ih]

set_option maxRecDepth 65536 in
/-- The loop goes from the node at X5 to height `t`. -/
theorem leads_findAncestor {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdHeaderRV64.image m) (still : Still S.I S.start m) {t : Nat}
    (chain : ChainAt G S (r 5) l) (lt : t < l.length) (goal : r 6 = BitVec.ofNat 64 t)
    (next : ∀ q, q 5 = back S (r 5) (l.length - 1 - t) → Keeps [1, 2, 10, 27] q r →
      Leads G.p G.lib ⟨0x2dad10#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2dad36#64, r, m⟩ post := by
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
    · go_run 126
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
      go_run 126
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
    · go_run 126
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q (parent q ?_) (by rv_keeps)) rfl
      · exact up
      · exact goal
      · exact done

set_option maxRecDepth 65536 in
/-- The node at X10 points to a parent and has a height. The function stores the
pointer to the older ancestor. -/
theorem leads_buildAncestor (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdHeaderRV64.image m)
    (ready : Ready G S r m [(r 10 + 8#64, 8)] [(r 10, 8), (r 10 + 56#64, 4)] (G.deep + 8) 0)
    (shown : Shown G.p.readable 8 (r 10, 8)) (shown' : Shown G.p.readable 4 (r 10 + 56#64, 4))
    (own : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 8))
    (parent : ChainAt G S (readLE m (r 10) 8) l)
    (height : readLE m (r 10 + 56#64) 4 = BitVec.ofNat 64 l.length) (some : l ≠ [])
    (low : l.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64NodeBuildAncestorBase, r, m⟩
      (Returned G ⟨btcdRV64NodeBuildAncestorBase, r, m⟩ [(r 10 + 8#64, 8)] 0 fun _ heap =>
        readLE heap (r 10 + 8#64) 8 =
          back S (readLE m (r 10) 8) (l.length - 1 - skipHeight l.length)) := by
  obtain _ | ⟨head, rest⟩ := l
  · exact absurd rfl some
  have pos : 0 < (head :: rest).length := by simp
  have below := skipHeight_lt pos
  have flag := rt.flag
  have own₁ := parent.1.own
  have shown₁ := parent.1.shown
  have height₁ := parent.1.height
  have low₁ := parent.1.low
  go_start 8
  go_run
  rw [ite_eq_right parent.1.some]
  go_run
  rw [height_signed low, BitVec.and_comm (BitVec.ofNat 64 (head :: rest).length) (_ + _),
    skip_word low]
  have pos' : ¬(BitVec.ofNat 64 (skipHeight (head :: rest).length)).toInt < 0 := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    omega
  rw [ite_eq_right pos']
  rw [List.length_cons] at below ⊢
  go_run
  rw [height_signed (by omega), ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
  refine leads_findAncestor code (now.stores (by region)).world.still (l := head :: rest) parent
    (t := skipHeight (rest.length + 1)) (by rw [List.length_cons]; omega) rfl
    fun q found kept => ?_
  simp only [↓readPut] at found
  have q2 : q 2 = r 2 + 18446744073709551608#64 := by rw [kept 2 (by simp)]; simp only [↓readPut]
  have q10 : q 10 = r 10 := by rw [kept 10 (by simp)]; simp only [↓readPut]
  have q27 : q 27 = G.thread := by rw [kept 27 (by simp)]; simp only [↓readPut]
  go_run
  go_meet 0x2dad2c [5, 10] with v heap
  go_run
  go_return
  exact read_eight ..

end BtcLean.Impl.ISA.RV64.Chain
