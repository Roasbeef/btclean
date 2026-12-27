import BtcLean.Impl.ISA.RV64.Chain.MostWork.Choice
import BtcLean.Impl.ISA.RV64.Chain.MostWork.FailTip
import BtcLean.Impl.ISA.RV64.Chain.TreeBack

/-!
  # The rounds of the choice of the best chain in Core on RV64

  Checked claims:
  * `leads_rounds`: the program looks at the greatest candidate until the node can follow it. It
    removes the other candidates that it has seen.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {K : ChainPlace}
  {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {c : Nat}

/-- The registers that hold the addresses of the state and of the frame. -/
def SelectRegs (K : ChainPlace) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 208#64 ∧ u 9 = r 2 - 160#64 ∧ u 18 = K.state + 152#64 ∧ u 19 = K.state + 160#64 ∧
    u 20 = r 2 - 168#64 ∧ u 26 = K.state ∧ Keeps [3, 4] u r

/-- The end of the rounds. The result is in S6. -/
def RoundsEnd (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (K : ChainPlace) (V : ChainView) (r : Nat → Word) (m : Memory) (v : Nat → Word)
    (fin : Memory) : Prop :=
  ∃ W c, Selecting p lib H cell K V r m W c fin ∧ SelectRegs K r v ∧ Selected K V W (v 22)

/-- The first node of a set is not the header. -/
private theorem head_other {h : Word} {l : List Word} (nodup : (h :: l).Nodup) (some : l ≠ []) :
    l.headD h ≠ h := by
  cases l with
  | nil => exact absurd rfl some
  | cons x l =>
    rintro (rfl : x = h)
    exact (List.nodup_cons.mp nodup).1 (.head _)

set_option maxRecDepth 65536 in
/-- The rounds start at +70 if there is a candidate. -/
theorem leads_rounds (cover : TipCover p lib H)
    (stack : Owned p.readable p.writable 16 (selectStack r))
    (room : ∃ k, H.room m (k + unmarked K V)) (known : KnownBlocks K.tree K.known)
    (state : Selecting p lib H cell K V r m V' c heap) (regs : SelectRegs K r u) :
    Leads p lib ⟨if V'.tips.list.headD (K.state + 160#64) = K.state + 160#64
        then coreRV64FindMostWorkBase + 272#64 else coreRV64FindMostWorkBase + 70#64, u, heap⟩
      (Reached (coreRV64FindMostWorkBase + 274#64) (RoundsEnd p lib H cell K V r m)) := by
  induction size : V'.tips.list.length using Nat.strong_induction_on
    generalizing V' u heap c with
  | _ n ih =>
  have ⟨host, code, _⟩ := state.saved
  have code' := code.chain .findMostWork
  have ⟨u2, u9, u18, u19, u20, u26, kept⟩ := id regs
  have tips := state.here.tips
  rcases List.eq_nil_or_concat V'.tips.list with none | ⟨xs, x, order⟩
  · rw [ite_eq_left (by rw [none]; rfl)]
    rv_run code' 274
    exact reached ⟨V', c, state, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩, .inl ⟨by rv_fact, none⟩⟩
  rw [List.concat_eq_append] at order
  have inside : x ∈ V'.tips.list := by simp [order]
  have some : V'.tips.list.headD (K.state + 160#64) ≠ K.state + 160#64 :=
    head_other tips.nodup (List.ne_nil_of_mem inside)
  rw [ite_eq_right some]
  have mem := state.here.known x inside
  have real := known.nonzero _ mem
  have own := tips.own x inside
  have holds := tips.holds x inside
  have keep := host.keep
  rv_run code'
  rv_call (leads_treeBack (c := true) (t := V'.tips) (h := K.state + 160#64) (xs := xs)
    (x := x) (y := K.state + 160#64) (ys := [])) code.tree (tree := tips.tree)
    (nodup := tips.nodup) (shown := tips.shown) (split := by simp [order]) with q e1 changes q10
  obtain rfl : heap = e1 := .symm <| funext fun a => changes a fun _ mem => nomatch mem
  have start : Later p heap heap := .refl
  have code' := code.chain .findMostWork
  rv_run code' 162 272
  rw [ite_eq_right real]
  rv_run code' 162
  refine leads_pause (known := fun e1 => Changes [(r 2 - 168#64, 8)] heap e1 ∧
    readLE e1 (r 2 - 168#64) 8 = V'.key x ∧ Later p heap e1)
    ⟨by region, by rv_fact, by assumption⟩ ?_
  rintro e1 ⟨stores, value, after⟩
  have state1 := state.quiet stores (List.forall_mem_singleton.mpr (by region)) after
  have ⟨_, code, _⟩ := state1.saved
  refine (leads_walkDown code known state1.here state1.stored mem (by rv_fact) (by rv_fact)).bind ?_
  rintro ⟨_, v, _⟩ ⟨rfl, same, ⟨rfl, good⟩ | ⟨rfl, z, last, v8, path, off, flag, v25, moved⟩⟩
  · dsimp only at same state1 ⊢
    replace same : Keeps [1, 2, 3, 4, 9, 18, 19, 20, 21, 22, 26, 27] v _ := same
    have v22 : v 22 = V'.key x := by rv_fact
    refine reached ⟨V', c, state1, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩, .inr ⟨?_, x, by simp [order], ?_⟩⟩
    · rw [v22, ← state.narrowed.usable]
      exact good
    · rw [v22, state.narrowed.key]
  · dsimp only at same state1 v8 v25 moved ⊢
    replace same : Keeps [1, 2, 3, 4, 9, 18, 19, 20, 21, 22, 26, 27] v _ := same
    refine (leads_failTip (H := H) cover stack room known state1 mem last path off flag value ?_
      (by rv_fact) v8 (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) rfl v25
      (by rv_fact)).bind ?_
    · exact moved.imp_left fun ⟨v12, _, top⟩ => ⟨by rv_fact, top⟩
    rintro ⟨_, w, e2⟩ ⟨rfl, W, c2, state2, sub, gone, kept2⟩
    dsimp only at state2 sub gone kept2 ⊢
    replace kept2 : Keeps [2, 3, 4, 9, 18, 19, 20, 26] w v := kept2
    have ⟨host, code, _⟩ := state2.saved
    have own := state2.here.tips.object
    have first := state2.here.tips.tree.first
    have code' := code.chain .findMostWork
    rv_run code' 70 272
    have fewer : W.tips.list.length < n := by
      refine size ▸ lt_of_le_of_ne sub.length_le fun same => ?_
      rw [sub.eq_of_length same] at gone
      exact gone x inside (by rw [state.narrowed.key])
    exact ih _ fewer state2 ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩ rfl

end BtcLean.Impl.ISA.RV64.Chain
