import BtcLean.Impl.ISA.RV64.Chain.MostWork.Choice
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Rounds
import BtcLean.Impl.ISA.X86.Chain.MostWork.FailTip
import BtcLean.Impl.ISA.X86.Chain.MostWork.WalkDown
import BtcLean.Impl.ISA.X86.Chain.TreeBack

/-!
  # The rounds of the choice of the best chain in Core on x86-64

  Checked claims:
  * `leads_rounds`: the program looks at the greatest candidate until the node can follow it. It
    removes the other candidates that it has seen.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView KnownBlocks Selected changes_frozen
  head_other unmarked)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {K : ChainPlace}
  {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {g : Flags} {c : Nat}

/-- The end of the rounds. The result is in R15. -/
def RoundsEnd (p : Permissions) (H : Heap (UserData p)) (fs : Word) (K : ChainPlace)
    (V : ChainView) (r : Nat → Word) (m : Memory) (v : Nat → Word) (fin : Memory) : Prop :=
  ∃ W c, Selecting p H fs K V r m W c fin ∧ v 4 = r 4 - 168#64 ∧ Forward v ∧
    Selected K V W (v 15)

set_option maxRecDepth 65536 in
/-- The rounds start at +80 if there is a candidate. The header of the set is in RDI. -/
theorem leads_rounds (host : Host p lib fs) (cover : TipCover p lib H)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4456#64, 4456))
    (room : ∃ k, H.room m (k + unmarked K V)) (known : KnownBlocks K.tree K.known)
    (state : Selecting p H fs K V r m V' c heap) (u4 : u 4 = r 4 - 168#64) (u14 : u 14 = K.state)
    (u7 : u 7 = K.state + 160#64) (df : Forward u) :
    Leads p lib ⟨if V'.tips.list.headD (K.state + 160#64) = K.state + 160#64
        then coreAMD64FindMostWorkBase + 569#64 else coreAMD64FindMostWorkBase + 80#64,
          u, g, heap, fs⟩
      (Reached (coreAMD64FindMostWorkBase + 576#64) fs (RoundsEnd p H fs K V r m)) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  induction size : V'.tips.list.length using Nat.strong_induction_on
    generalizing V' u g heap c with
  | _ n ih =>
  have ⟨code, _⟩ := state.saved
  have code' := code.chain .findMostWork
  have tips := state.here.tips
  rcases List.eq_nil_or_concat V'.tips.list with none | ⟨xs, x, order⟩
  · rw [ite_eq_left (by rw [none]; rfl)]
    x_run code' 576
    exact reached ⟨V', c, state, by x_fact, by x_fact, .inl ⟨by x_fact, none⟩⟩
  rw [List.concat_eq_append] at order
  have inside : x ∈ V'.tips.list := by simp [order]
  have some : V'.tips.list.headD (K.state + 160#64) ≠ K.state + 160#64 :=
    head_other tips.nodup (List.ne_nil_of_mem inside)
  rw [ite_eq_right some]
  have mem := state.here.known x inside
  have real := known.nonzero _ mem
  x_run code'
  refine leads_pause (known := fun e1 => Changes [(r 4 - 176#64, 8)] heap e1 ∧
    readLE e1 (r 4 - 176#64) 8 = 4143173#64) ⟨by region, by x_fact⟩ ?_
  clear code code' tips
  rintro e1 ⟨push, ret⟩
  have state1 := state.quiet host push (changes_frozen (p := user p) push
    (by simpa using by region)) (by region) (by region) (by region)
  clear push
  have ⟨code, _⟩ := state1.saved
  have tips := state1.here.tips
  have own : Owned (reads p) (writes p) 8 (x, 40) := tips.own x inside
  have holds := tips.holds x inside
  x_call (leads_treeBack (c := true) (t := V'.tips) (h := K.state + 160#64) (xs := xs)
    (x := x) (y := K.state + 160#64) (ys := [])) code.tree (tree := tips.tree)
    (nodup := tips.nodup) (shown := tips.shown) (split := by simp [order]) with q e2 changes q0
  obtain rfl : e1 = e2 := .symm <| funext fun a => changes a fun _ mem => nomatch mem
  clear changes
  have code' := code.chain .findMostWork
  x_run code' 103 569
  rw [ite_eq_right real]
  x_run code' 195
  refine leads_pause (known := fun e2 => Changes [(r 4 - 104#64, 8)] e1 e2 ∧
    readLE e2 (r 4 - 104#64) 8 = V'.key x) ⟨by region, by x_fact⟩ ?_
  clear code code' tips own holds
  rintro e2 ⟨stores, value⟩
  have state2 := state1.quiet host stores (changes_frozen (p := user p) stores
    (by simpa using by region)) (by region) (by region) (by region)
  clear stores
  have ⟨code, _⟩ := state2.saved
  refine (leads_walkDown code known state2.here state2.stored mem (by x_fact) (by x_fact)
    (by x_fact)).bind ?_
  rintro ⟨_, v, _, _, _⟩ ⟨rfl, rfl, same, df,
    ⟨rfl, good⟩ | ⟨rfl, z, last, v3, path, off, flag, v13, moved⟩⟩
  · dsimp only at same state2 df ⊢
    replace same : Keeps [4, 12, 14, 15] v _ := same
    have v15 : v 15 = V'.key x := by x_fact
    refine reached ⟨V', c, state2, by x_fact, df, .inr ⟨?_, x, by simp [order], ?_⟩⟩
    · rw [v15, ← state.narrowed.usable]
      exact good
    · rw [v15, state.narrowed.key]
  · dsimp only at same state2 v3 v13 moved df ⊢
    replace same : Keeps [4, 12, 14, 15] v _ := same
    refine from_there (leads_failTip (H := H) host cover stack room known state2 mem last path off
      flag value ?_ (by x_fact) v3 (by x_fact) (by x_fact) v13 df) ?_
    · refine moved.imp_left fun ⟨v6, _, top⟩ => ⟨?_, top⟩
      x_fact
    rintro w g3 e3 ⟨W, c2, state3, sub, gone, w4, w14, df3⟩
    have ⟨code, _, _, _, _, _, _, _, _, slot, _⟩ := state3.saved
    have own : Owned (reads p) (writes p) 8 (K.state + 160#64, 40) := state3.here.tips.object
    have first := state3.here.tips.tree.first
    have code' := code.chain .findMostWork
    x_run code' 80 569
    have fewer : W.tips.list.length < n := by
      refine size ▸ lt_of_le_of_ne sub.length_le fun same => ?_
      rw [sub.eq_of_length same] at gone
      exact gone x inside (by rw [state.narrowed.key])
    exact ih _ fewer state3 (by x_fact) (by x_fact) (by x_fact) (by x_fact) rfl

end BtcLean.Impl.ISA.X86.Chain
