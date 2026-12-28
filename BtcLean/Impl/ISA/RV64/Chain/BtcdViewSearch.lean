import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.ForkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.Go.ViewAt

/-!
  # The search for the fork point in btcd on RV64

  findFork gets a view, which has one chain in an array, and a node of any
  chain. It first goes back to the height of the view. Then it follows the
  parents until it finds a node of the array.

  Checked claims:
  * `leads_viewAncestor`: the first loop finds the block at the height of the
    view.
  * `leads_viewLoop`: the second loop finds the fork.
  * `leads_viewSearch`: findFork returns the last common block of the two
    chains, for all chains.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader} {t : Word}

set_option maxRecDepth 65536 in
/-- The loop of `Ancestor` inside findFork goes from the node at X11 to height
`t`. -/
theorem leads_viewAncestor {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdViewRV64.image m) (still : Still S.I S.start m) {t : Nat}
    (chain : ChainAt G S (r 11) l) (lt : t < l.length) (goal : r 7 = BitVec.ofNat 64 t)
    (next : ∀ q, q 11 = back S (r 11) (l.length - 1 - t) → Keeps [1, 2, 6, 7, 10, 27] q r →
      Leads G.p G.lib ⟨0x2e9064#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2e90aa#64, r, m⟩ post := by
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
    have parent (q : Nat → Word) (done : q 11 = back S (readLE S.start (r 11) 8)
        (rest.length - 1 - t)) : q 11 = back S (r 11) (rest.length - t) := by
      rw [done, show rest.length - t = rest.length - 1 - t + 1 by omega, back]
    go_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · go_run 146
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q (parent q ?_) (by rv_keeps)) rfl
      · exact up
      · exact goal
      · exact done
    go_run
    rw [skip_word (by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [count_le (by omega) (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      go_run 146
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
    · go_run 146
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q (parent q ?_) (by rv_keeps)) rfl
      · exact up
      · exact goal
      · exact done

set_option maxRecDepth 65536 in
/-- The loop of findFork goes back to the first node on the view. The blocks of
the chain above the node at X11 are not on the view. -/
theorem leads_viewLoop {post : Btcd.RiscV.State → Prop} {v : Word} {lb : List BlockHeader}
    (code : Linked G.p BtcdViewRV64.image m) (still : Still S.I S.start m)
    (view : ViewAt G S v t lb) (chain : ChainAt G S (r 11) l) (le : l.length ≤ lb.length)
    (nodes : r 5 = readLE S.start (v + 8#64) 8) (size : r 6 = BitVec.ofNat 64 lb.length)
    (next : ∀ q c, ForkAt S (r 11) l t lb c → q 11 = back S (r 11) (l.length - c) →
      Keeps [1, 2, 27] q r → Leads G.p G.lib ⟨0x2e909a#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2e906e#64, r, m⟩ post := by
  induction l generalizing r with
  | nil =>
    go_run
    rw [ite_eq_left (show r 11 = 0#64 from chain)]
    refine next _ 0 ⟨le_rfl, Nat.zero_le _, ?_, fun d pos low => by cases pos.trans_le low⟩ rfl
      (by rv_keeps)
    have none := view.chain.drop (k := lb.length) le_rfl
    rw [List.drop_length] at none
    exact (show r 11 = 0#64 from chain).trans (show _ = 0#64 from none).symm
  | cons head rest ih =>
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown := node.shown
    have height := node.height
    have low := node.low
    have low' := view.chain.low
    rw [List.length_cons] at le
    go_run
    rw [ite_eq_right node.some]
    go_run
    rw [height_signed (by omega)] at *
    rw [ite_eq_right (by rw [toInt_small (by omega)]; omega)]
    go_run
    rw [height_signed low', ite_eq_left (by
      rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    have at_ := view.nodes rest.length (by omega)
    have own₁ := view.inner.part (word_part _ (k := rest.length) (by omega))
    have shown₁ := word_shown view.words (k := rest.length) (by omega)
    go_run
    rw [ite_eq_right (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
    go_run 122
    rw [count_shift, BitVec.add_comm (BitVec.ofNat 64 _)]
    go_run
    refine leads_branch (fun found => ?_) fun other => ?_
    · refine next _ (rest.length + 1) ⟨by simp, le, ?_, fun d pos low => ?_⟩ ?_ (by rv_keeps)
      · rw [List.length_cons, Nat.sub_self, back, ← found, Nat.sub_sub, Nat.add_comm 1]
      · rw [List.length_cons] at low
        omega
      · simp only [List.length_cons, Nat.sub_self, back, ↓readPut]
    · go_run 86
      refine ih (r := _) ?_ (by omega) ?_ ?_ fun q c fork done kept => next q c
        (fork.push rfl fun same => other ?_) (done.trans ?_) (by rv_keeps)
      · exact up
      · exact nodes
      · exact size
      · rw [Nat.sub_sub, Nat.add_comm 1, ← same]
      · have := fork.le
        simp only [↓readPut]
        rw [List.length_cons, Nat.succ_sub this, back]

set_option maxRecDepth 65536 in
/-- findFork returns the last common block of a chain and the view. -/
theorem leads_viewSearch {lb : List BlockHeader} (code : Linked G.p BtcdViewRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16)] [] (G.deep + 8) 0)
    (view : ViewAt G S (r 10) t lb) (chain : ChainAt G S (r 11) l) :
    Leads G.p G.lib ⟨btcdRV64ViewSearchBase, r, m⟩
      (Returned G ⟨btcdRV64ViewSearchBase, r, m⟩ [(r 2 + 8#64, 16)] 0 fun q _ =>
        ∃ c, ForkAt S (r 11) l t lb c ∧ q 10 = back S (r 11) (l.length - c)) := by
  have own₀ := view.own
  have shown₀ := view.shown
  have size₀ := view.size
  have low₀ := view.chain.low
  have none := view.chain.drop (k := lb.length) le_rfl
  rw [List.drop_length] at none
  go_start 8
  go_run
  obtain _ | ⟨head, rest⟩ := l
  · rw [ite_eq_left (show r 11 = 0#64 from chain)]
    go_run
    go_return
    refine ⟨0, ⟨le_rfl, Nat.zero_le _, ?_, fun d pos low => by cases pos.trans_le low⟩, ?_⟩
    · exact (show r 11 = 0#64 from chain).trans (show _ = 0#64 from none).symm
    · exact (show r 11 = 0#64 from chain).symm
  obtain ⟨node, up, skip, work⟩ := id chain
  have own := node.own
  have shown := node.shown
  have height := node.height
  have low := node.low
  rw [ite_eq_right node.some]
  go_run
  rw [height_signed (by omega)]
  have rest' (q : Nat → Word) (l' : List BlockHeader) (chain' : ChainAt G S (q 11) l')
      (le : l'.length ≤ lb.length) (top : q 2 = r 2 + 18446744073709551608#64)
      (thread' : q 27 = r 27) (at_ : q 10 = r 10) (size : q 6 = BitVec.ofNat 64 lb.length)
      (lift : ∀ c, ForkAt S (q 11) l' t lb c →
        ForkAt S (r 11) (head :: rest) t lb c ∧
          back S (q 11) (l'.length - c) = back S (r 11) ((head :: rest).length - c)) :
      Leads G.p G.lib ⟨0x2e9064#64, q, Btcd.RiscV.storeLE 8
        (Btcd.RiscV.storeLE 8 m (r 2 + 18446744073709551608#64) (r 1))
        (r 2 + 18446744073709551608#64) (r 1)⟩
        (Returned G ⟨btcdRV64ViewSearchBase, r, m⟩ [(r 2 + 8#64, 16)] 0 fun q _ =>
          ∃ c, ForkAt S (r 11) (head :: rest) t lb c ∧
            q 10 = back S (r 11) ((head :: rest).length - c)) := by
    go_run 86
    refine leads_viewLoop (v := r 10) (l := l') (lb := lb) (t := t) code
      (now.stores (by region)).world.still view ?_ le ?_ ?_ fun u c fork done kept => ?_
    · exact chain'
    · rfl
    · exact size
    simp only [↓readPut] at fork done
    go_run
    go_return
    obtain ⟨one, two⟩ := lift c fork
    exact ⟨c, one, two⟩
  obtain _ | ⟨last, lower⟩ := lb
  · have neg : (BitVec.signExtend 64 (BitVec.setWidth 32
        (BitVec.ofNat 64 ([] : List BlockHeader).length + 18446744073709551615#64))).toInt = -1 :=
      by decide
    rw [neg, toInt_small (by omega), ite_eq_right (by omega)]
    go_run
    go_return
    have start := chain.drop (k := (head :: rest).length) le_rfl
    rw [List.drop_length] at start
    replace start : _ = 0#64 := start
    have empty : t = 0#64 := view.chain
    exact ⟨0, ⟨Nat.zero_le _, le_rfl, start.trans empty.symm,
      fun d pos _ low => by cases pos.trans_le low⟩, start.symm⟩
  rw [List.length_cons] at low₀
  rw [List.length_cons, count_pred, height_signed (by omega), toInt_small (by omega),
    toInt_small (by omega)]
  refine leads_branch (fun low => ?_) fun high => ?_
  · refine rest' _ (head :: rest) chain ?_ ?_ ?_ ?_ ?_ fun c fork => ⟨fork, rfl⟩
    · simp only [List.length_cons]
      omega
    all_goals rfl
  · go_run
    rw [toInt_small (by omega), ite_eq_left (by omega)]
    refine leads_viewAncestor (t := lower.length) (l := head :: rest) code
      (now.stores (by region)).world.still chain ?_ rfl fun q done kept => ?_
    · simp only [List.length_cons]
      omega
    have there := chain.drop (k := rest.length - lower.length) (by simp; omega)
    have same : (head :: rest).length - 1 - lower.length = rest.length - lower.length := by simp
    rw [same] at done
    simp only [↓readPut] at done
    refine rest' q ((head :: rest).drop (rest.length - lower.length)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [done]
      exact there
    · rw [List.length_drop, List.length_cons, List.length_cons]
      omega
    all_goals try simp only [readKnown]
    · rfl
    · intro c fork
      exact fork.lift (by simp only [List.length_cons]; omega)

end BtcLean.Impl.ISA.RV64.Chain
