import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.ForkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.Go.ViewAt
import BtcLean.Impl.ISA.X86.Chain.BtcdBuildAncestor

/-!
  # The search for the fork point in btcd on x86-64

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

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (ChainAt Given ViewAt back back_add count_pred count_shift skipHeight skipHeight_lt word_part
    word_shown)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (ForkAt height_signed)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader} {t : Word}
  {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop of `Ancestor` inside findFork goes from the node at RBX to height
`t`. -/
theorem leads_viewAncestor {post : State → Prop} (code : Linked G.p BtcdViewAMD64.image m)
    (still : Still S.I S.start m) {t : Nat} (chain : ChainAt G.base S (r 3) l) (lt : t < l.length)
    (goal : r 2 = BitVec.ofNat 64 t) (forward : Forward r)
    (next : ∀ q g, q 3 = back S (r 3) (l.length - 1 - t) → Keeps [0, 1, 2, 4, 5, 14, 46, 47] q r →
      Forward q → Leads G.p G.lib ⟨0x7b4e23#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b4e60#64, r, f, m, fs⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r f with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown : Shown (reads G.p) 8 (r 3, 120) := node.shown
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
    have parent (q : Nat → Word) (done : q 3 = back S (readLE S.start (r 3) 8)
        (rest.length - 1 - t)) : q 3 = back S (r 3) (rest.length - t) := by
      rw [done, show rest.length - t = rest.length - 1 - t + 1 by omega, back]
    xgo_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · xgo_run 96
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear' => next q g (parent q ?_) (by x_keeps) clear') rfl
      · exact up
      · exact goal
      · exact done
    xgo_run
    simp only [less_one, narrow_ofNat, less_one_of (show rest.length < 2 ^ 32 by omega)]
    rw [skip_bits (show rest.length < 2 ^ 31 by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [toInt_small32 (by omega), toInt_small32 (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      xgo_run 96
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
    · xgo_run 96
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear' => next q g (parent q ?_) (by x_keeps) clear') rfl
      · exact up
      · exact goal
      · exact done

set_option maxRecDepth 65536 in
/-- The loop of findFork goes back to the first node on the view. The blocks of
the chain above the node at RBX are not on the view. -/
theorem leads_viewLoop {post : State → Prop} {v : Word} {lb : List BlockHeader}
    (code : Linked G.p BtcdViewAMD64.image m) (still : Still S.I S.start m)
    (view : ViewAt G.base S v t lb) (chain : ChainAt G.base S (r 3) l) (le : l.length ≤ lb.length)
    (nodes : r 2 = readLE S.start (v + 8#64) 8) (forward : Forward r)
    (size : r 1 = BitVec.ofNat 64 lb.length)
    (next : ∀ q g c, ForkAt S (r 3) l t lb c → q 3 = back S (r 3) (l.length - c) →
      Keeps [4, 5, 14, 46, 47] q r → Forward q →
      Leads G.p G.lib ⟨0x7b4e53#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b4e2c#64, r, f, m, fs⟩ post := by
  induction l generalizing r f with
  | nil =>
    xgo_run
    rw [ite_eq_left (show r 3 = 0#64 from chain)]
    refine next _ _ 0 ⟨le_rfl, Nat.zero_le _, ?_, fun d pos low => by cases pos.trans_le low⟩ rfl
      (by x_keeps) (by x_side)
    have none := view.chain.drop (k := lb.length) le_rfl
    rw [List.drop_length] at none
    exact (show r 3 = 0#64 from chain).trans (show _ = 0#64 from none).symm
  | cons head rest ih =>
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown : Shown (reads G.p) _ _ := node.shown
    have height := node.height
    have low := node.low
    have low' := view.chain.low
    rw [List.length_cons] at le
    xgo_run
    rw [ite_eq_right node.some]
    xgo_run
    simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)]
    rw [ite_eq_right (by rw [toInt_small32 (by omega)]; omega)]
    xgo_run
    simp only [narrow_ofNat]
    rw [ite_eq_left (by rw [toInt_small32 (by omega), toInt_small32 (by omega)]; omega)]
    have at_ := view.nodes rest.length (by omega)
    have own₁ := view.inner.part (word_part _ (k := rest.length) (by omega))
    have shown₁ : Shown (reads G.p) _ _ := word_shown view.words (k := rest.length) (by omega)
    rw [← count_shift] at at_ own₁ shown₁
    xgo_run 69
    rw [height_signed (by omega)]
    xgo_run
    rw [ite_eq_right (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
    xgo_run
    refine leads_branch (fun found => ?_) fun other => ?_
    · refine next _ _ (rest.length + 1) ⟨by simp, le, ?_, fun d pos low => ?_⟩ ?_
        (by x_keeps) (by x_side)
      · rw [List.length_cons, Nat.sub_self, back, ← found, Nat.sub_sub, Nat.add_comm 1]
      · rw [List.length_cons] at low
        omega
      · simp only [List.length_cons, Nat.sub_self, back, ↓readPut]
    · xgo_run 44
      refine ih (r := _) ?_ (by omega) ?_ ?_ ?_ fun q g c fork done kept forward => next q g c
        (fork.push rfl fun same => other ?_) (done.trans ?_) (by x_keeps) forward
      · exact up
      · exact nodes
      · x_side
      · exact size
      · rw [Nat.sub_sub, Nat.add_comm 1, ← same]
      · have := fork.le
        simp only [↓readPut]
        rw [List.length_cons, Nat.succ_sub this, back]

set_option maxRecDepth 65536 in
/-- findFork returns the last common block of a chain and the view. -/
theorem leads_viewSearch {lb : List BlockHeader} (code : Linked G.p BtcdViewAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] [] (G.deep + 16) 0)
    (view : ViewAt G.base S (r 0) t lb) (chain : ChainAt G.base S (r 3) l) :
    Leads G.p G.lib ⟨btcdAMD64ViewSearchBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewSearchBase, r, f, m, fs⟩ [(r 4 + 8#64, 16)] 0 fun q _ =>
        ∃ c, ForkAt S (r 3) l t lb c ∧ q 0 = back S (r 3) (l.length - c)) := by
  have own₀ := view.own
  have shown₀ : Shown (reads G.p) _ _ := view.shown
  have size₀ := view.size
  have low₀ := view.chain.low
  have none := view.chain.drop (k := lb.length) le_rfl
  rw [List.drop_length] at none
  xgo_start 8
  obtain _ | ⟨head, rest⟩ := l
  · rw [ite_eq_left (show r 3 = 0#64 from chain)]
    xgo_run
    xgo_return
    refine ⟨0, ⟨le_rfl, Nat.zero_le _, ?_, fun d pos low => by cases pos.trans_le low⟩, ?_⟩
    · exact (show r 3 = 0#64 from chain).trans (show _ = 0#64 from none).symm
    · exact (show r 3 = 0#64 from chain).symm
  obtain ⟨node, up, skip, work⟩ := id chain
  have own := node.own
  have shown : Shown (reads G.p) _ _ := node.shown
  have height := node.height
  have low := node.low
  rw [ite_eq_right node.some]
  xgo_run
  have few : rest.length < 2 ^ 32 := by omega
  have rest' (q : Nat → Word) (g : Flags) (l' : List BlockHeader)
      (chain' : ChainAt G.base S (q 3) l') (le : l'.length ≤ lb.length)
      (at_ : q 0 = r 0) (size : q 1 = BitVec.ofNat 64 lb.length)
      (kept : Keeps [4, 5, 14, 46, 47] q (put (put r 4 (r 4 + 18446744073709551608#64)) 5
        (r 4 + 18446744073709551608#64))) (forward : Forward q)
      (lift : ∀ c, ForkAt S (q 3) l' t lb c →
        ForkAt S (r 3) (head :: rest) t lb c ∧
          back S (q 3) (l'.length - c) = back S (r 3) ((head :: rest).length - c)) :
      Leads G.p G.lib ⟨0x7b4e23#64, q, g,
        Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551608#64) (r 5), fs⟩
        (Returned G ⟨btcdAMD64ViewSearchBase, r, f, m, fs⟩ [(r 4 + 8#64, 16)] 0 fun q _ =>
          ∃ c, ForkAt S (r 3) (head :: rest) t lb c ∧
            q 0 = back S (r 3) ((head :: rest).length - c)) := by
    xgo_run 44
    refine leads_viewLoop (v := r 0) (l := l') (lb := lb) (t := t) code
      (now.stores (by region)).world.still view ?_ le ?_ (by x_side) ?_
      fun u g c fork done kept' forward => ?_
    · exact chain'
    · rfl
    · exact size
    simp only [↓readPut] at fork done
    have q4 : u 4 = r 4 + 18446744073709551608#64 := by
      rw [kept' 4 (by simp)]
      simp only [↓readPut]
    have q5 : u 5 = r 4 + 18446744073709551608#64 := by
      rw [kept' 5 (by simp)]
      simp only [↓readPut]
    have q14 : u 14 = G.thread := by
      rw [kept' 14 (by simp)]
      simp only [↓readPut]
    have q46 : u 46 = 0#64 := by
      rw [kept' 46 (by simp)]
      simp only [↓readPut]
    have q47 : u 47 = 0#64 := by
      rw [kept' 47 (by simp)]
      simp only [↓readPut]
    xgo_run
    xgo_return
    obtain ⟨one, two⟩ := lift c fork
    exact ⟨c, one, two⟩
  obtain _ | ⟨last, lower⟩ := lb
  · rw [ite_eq_right (by
      rw [narrow_ofNat, toInt_small32 (by omega), show (BitVec.setWidth 32 (BitVec.ofNat 64
        ([] : List BlockHeader).length + 18446744073709551615#64)).toInt = -1 by decide]
      omega)]
    xgo_run
    xgo_return
    have start := chain.drop (k := (head :: rest).length) le_rfl
    rw [List.drop_length] at start
    replace start : _ = 0#64 := start
    have empty : t = 0#64 := view.chain
    exact ⟨0, ⟨Nat.zero_le _, le_rfl, start.trans empty.symm,
      fun d pos _ low => by cases pos.trans_le low⟩, start.symm⟩
  rw [List.length_cons] at low₀
  rw [List.length_cons, count_pred]
  simp only [narrow_ofNat]
  rw [toInt_small32 (by omega), toInt_small32 (by omega)]
  refine leads_branch (fun low => ?_) fun high => ?_
  · refine rest' _ _ (head :: rest) chain ?_ ?_ ?_ (by x_keeps) (by x_side) fun c fork =>
      ⟨fork, rfl⟩
    · simp only [List.length_cons]
      omega
    all_goals rfl
  · xgo_run
    simp only [narrow_ofNat]
    rw [toInt_small32 (by omega), ite_eq_left (by simp)]
    refine leads_viewAncestor (t := lower.length) (l := head :: rest) code
      (now.stores (by region)).world.still chain ?_ rfl (by x_side) fun q g done kept forward => ?_
    · simp only [List.length_cons]
      omega
    have there := chain.drop (k := rest.length - lower.length) (by simp; omega)
    have same : (head :: rest).length - 1 - lower.length = rest.length - lower.length := by simp
    rw [same] at done
    simp only [↓readPut] at done
    refine rest' q g ((head :: rest).drop (rest.length - lower.length)) ?_ ?_ ?_ ?_ ?_ forward ?_
    · rw [done]
      exact there
    · rw [List.length_drop, List.length_cons, List.length_cons]
      omega
    · rw [kept 0 (by simp)]
      simp only [↓readPut]
    · rw [kept 1 (by simp)]
      simp only [↓readPut]
      rfl
    · x_keeps
    · intro c fork
      rw [done] at fork ⊢
      exact fork.lift (by simp only [List.length_cons]; omega)

end BtcLean.Impl.ISA.X86.Chain
