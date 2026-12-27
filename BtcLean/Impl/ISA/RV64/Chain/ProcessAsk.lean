import BtcLean.Impl.ISA.RV64.Chain.BlocksAt
import BtcLean.Impl.ISA.RV64.Chain.HoldExists
import BtcLean.Impl.ISA.RV64.Chain.ProcessCode
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven
import BtcLean.Impl.ISA.RV64.Chain.ProcessLibs
import BtcLean.Impl.ISA.RV64.Chain.ProcessRun

/-!
  # ProcessBlock asks whether btcd has a block

  Checked claims:
  * `BlockTree.word`: the status of a node says whether the database has its block.
  * `ProcessRun.exists`: the function calls blockExists and goes on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {n ms : List (Word × Nat)} {s s₀ : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c c₀ : CoinState} {depth e k N : Nat} {back x fl p d g w : Word}
  {B : BtcLean.Block} {j : Nat} {q : Nat → Word} {m : Memory} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {Z : SetView} {times : Nat → Prop} {K : Hash256}
  {post : State → Prop} {ks : List (Word × Nat)} {stored : Hash256 → Option BtcLean.Block}

/-- The status of a node says whether the database has its block. -/
theorem BlockTree.word (tree : BlockTree G C S ks stored f T W) (K : Hash256) :
    haveWord W (f (hashKey K)) = flagWord (stored K).isSome := by
  by_cases some : T K = []
  · have nil : f (hashKey K) = 0#64 := (tree.chain K).nil_iff.mpr some
    have none : stored K = none := by
      by_contra one
      exact tree.header one some
    rw [haveWord, ite_eq_left nil, none]
    rfl
  · have node : f (hashKey K) ≠ 0#64 := fun nil => some ((tree.chain K).nil_iff.mp nil)
    have data := tree.data K some
    rw [haveWord, ite_eq_right node, dataWord]
    cases one : stored K with
    | none =>
      rw [ite_eq_left (by_contra fun ne => data.mp ne one)]
      rfl
    | some B =>
      rw [ite_eq_right (data.mpr (by rw [one]; exact Option.some_ne_none B))]
      rfl

/-- The function calls blockExists for the hash `K`. The coins may move, and the coin cache may
have fewer coins. -/
theorem ProcessRun.exists
    (h : ProcessRun G V C S H n s t l W c depth e back x fl p B j q m)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (code : ProcessCode G C O m)
    (state : BlocksAt G V C S H.base H.b H.i H.v s₀ t c₀ W f T ms k)
    (kept : ∀ r ∈ ms, r ∈ H.kept) (status : s.status = s₀.status) (same : c.stored = c₀.stored)
    (deep : G.deep + 552 ≤ depth) (deep' : C.deep + 40 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 288)) (a₀ : q 10 = H.b)
    (text : Text G S (q 11) K.bytes) (even : (q 1).toNat % 2 = 0) (fits : c.count ≤ N)
    (cheap : 2 * G.fee + C.cost N ≤ e)
    (next : ∀ cs j' q' heap, j' ≤ c.count → q' 10 = flagWord (c₀.stored K).isSome →
      q' 11 = 0#64 →
      ProcessRun G V C S H n { s with coins := cs } t l W { c with count := j' } depth
        (e - (2 * G.fee + C.cost N)) back x fl p B j q' heap →
      Spares ((x + 8#64, 64) :: processFrame H) [(H.sp + 8#64, 16)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockExistsBase, q, m⟩ post := by
  have run := h.run
  hold_facts
  refine HoldRun.exists (K := K) (T := N) (d := depth - 40) (b := (x + 8#64, 64) :: processLeft H)
    libs.best.rt libs.best.index libs.best.coins libs.look libs.store given.best.store
    code.best.jumps code.best.index code.block code.best.coins given.sanity.types'.bool given.query
    run (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ state.own state.nodes kept state.off
    (fun some => ?_) ?_ a₀ text even fits cheap ?_
  · region
  · have part : Covered (processLeft H) (processFrame H) := by region
    refine List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, fun r mem => ?_⟩
    obtain ⟨u, at_, inside⟩ := part r mem
    exact ⟨u, .tail _ at_, inside⟩
  · simp only [processLeft, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    repeat' apply And.intro
    all_goals region
  · intro r mem y hit
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp, hit⟩
    · obtain ⟨u, at_, other⟩ := processFrame_split r mem y hit
      refine ⟨u, ?_, other⟩
      rcases List.mem_append.mp at_ with at_ | at_
      · exact List.mem_append_left _ at_
      · exact List.mem_append_right _ (.tail _ at_)
  · region
  · rw [status]
    exact state.tree.status K fun nil => some ((state.tree.chain K).nil_iff.mpr nil)
  · rw [same]
    exact state.tree.word K
  · intro cs j' q' heap ⟨few, answer, nil⟩ run spares frozen
    exact next cs j' q' heap few (by rw [answer, same]) nil
      (h.next run (rs := [(H.sp + 8#64, 16)]) (by region) spares) spares frozen

end BtcLean.Impl.ISA.RV64.Chain
