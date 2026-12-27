import BtcLean.Impl.ISA.RV64.Chain.MostWork.Above
import BtcLean.Impl.ISA.RV64.Chain.MostWork.DropTip
import BtcLean.Impl.ISA.RV64.Chain.MostWork.KnownBlocks
import BtcLean.Impl.ISA.RV64.Chain.MostWork.NoteEntry

/-!
  # The marks on the path down to a failed block in Core on RV64

  Checked claims:
  * `leads_markPath`: the program marks the entries above a failed block, and it removes them
    from the candidates.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell e x z : Word}
  {K : ChainPlace} {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {c : Nat}

/-- An entry above the failed block `z`. It has no flag yet, and the node cannot follow it. -/
def Condemned (K : ChainPlace) (V V' : ChainView) (z e : Word) : Prop :=
  e ∈ K.known ∧ e ≠ z ∧ V'.status e &&& 96#64 = 0#64 ∧ ¬Usable K.tree V.active V.status e

/-- The registers that the program keeps. -/
local notation "calm" => [2, 3, 4, 8, 9, 18, 19, 20, 26]

/-- The entries below an entry do not have its flags. -/
private theorem condemned_below (known : KnownBlocks K.tree K.known) (last : z ∈ K.known)
    (path : Above K.tree (Condemned K V V' z) z x) :
    x ∈ K.known ∧ Above K.tree
      (fun y => Condemned K V V' z y ∧ (K.tree.height y).toNat ≤ (K.tree.height x).toNat) z x := by
  induction path with
  | here => exact ⟨last, .here⟩
  | step one _ ih =>
    exact ⟨one.1, .step ⟨one, le_rfl⟩ (ih.2.imp fun y ⟨good, low⟩ =>
      ⟨good, low.trans (known.lower _ one.1 ih.1).le⟩)⟩

/-- The rest of the path after a mark. -/
private theorem condemned_rest {D T : Shape} {key : Word → Word}
    (known : KnownBlocks K.tree K.known) (last : z ∈ K.known) (one : x ∈ K.known)
    (path : Above K.tree (Condemned K V V' z) z (K.tree.prev x)) :
    Above K.tree (Condemned K V { V'.mark x D key with tips := T } z) z (K.tree.prev x) := by
  obtain ⟨inside, path⟩ := condemned_below known last path
  refine path.imp fun y ⟨⟨mem, off, clean, bad⟩, low⟩ => ⟨mem, off, ?_, bad⟩
  have lower := known.lower x one inside
  have ne : y ≠ x := by
    rintro rfl
    omega
  dsimp only
  rwa [Function.update_of_ne ne]

/-- The state after the loop. The candidates are some of the candidates of `V'`. The entry `x`
is not one of them if it is above the failed block `z`. -/
def MarkedPath (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (K : ChainPlace) (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView)
    (z x : Word) (u : Nat → Word) (heap : Memory) (v : Nat → Word) (fin : Memory) : Prop :=
  ∃ W c, Selecting p lib H cell K V r m W c fin ∧ W.tips.list.Sublist V'.tips.list ∧
    (x ≠ z → ∀ y ∈ W.tips.list, V.key y ≠ x) ∧ Keeps calm v u ∧
      readLE fin (r 2 - 168#64) 8 = readLE heap (r 2 - 168#64) 8

set_option maxRecDepth 65536 in
/-- The loop goes from the entry in S6 down to the failed block in S0. -/
theorem leads_markPath {f : Word} (cover : TipCover p lib H)
    (stack : Owned p.readable p.writable 16 (selectStack r))
    (room : ∃ k, H.room m (k + unmarked K V)) (known : KnownBlocks K.tree K.known)
    (last : z ∈ K.known) (path : Above K.tree (Condemned K V V' z) z x)
    (state : Selecting p lib H cell K V r m V' c heap)
    (value : readLE heap (r 2 - 160#64) 8 = x) (u2 : u 2 = r 2 - 208#64) (u8 : u 8 = z)
    (u9 : u 9 = r 2 - 160#64) (u18 : u 18 = K.state + 152#64) (u22 : u 22 = x)
    (u25 : u 25 = f) (failed : f ≠ 0#64) (u26 : u 26 = K.state) :
    Leads p lib ⟨if x = z then coreRV64FindMostWorkBase + 256#64
        else coreRV64FindMostWorkBase + 346#64, u, heap⟩
      (Reached (coreRV64FindMostWorkBase + 256#64)
        (MarkedPath p lib H cell K V r m V' z x u heap)) := by
  induction tall : (K.tree.height x).toNat using Nat.strong_induction_on
    generalizing x V' u heap c with
  | _ n ih =>
  cases path with
  | here =>
    rw [ite_eq_left rfl]
    exact reached ⟨V', c, state, .refl _, fun ne => absurd rfl ne, by rv_keeps, rfl⟩
  | step one rest =>
    obtain ⟨mem, other, clean, bad⟩ := id one
    rw [ite_eq_right other]
    have ⟨host, code, _⟩ := state.saved
    have code' := code.chain .findMostWork
    rv_run code' 324 350
    rw [ite_eq_right failed]
    refine (leads_noteEntry (H := H) cover stack state room mem clean bad value u2 u9 u22
      u26).bind ?_
    rintro ⟨_, v, e1⟩ ⟨rfl, D, key, c1, state1, kept1, slots1⟩
    dsimp only at state1 kept1 slots1 ⊢
    replace kept1 : Keeps [2, 3, 4, 8, 9, 18, 19, 20, 22, 23, 24, 25, 26] v u := kept1
    have ⟨host, code, _⟩ := state1.saved
    have value1 : readLE e1 (r 2 - 160#64) 8 = x := by rv_fact
    have code' := code.chain .findMostWork
    have slot : Shown p.readable 8 (r 2 - 160#64, 8) := by region
    rv_run code'
    refine (leads_dropTip (H := H) (back := coreRV64FindMostWorkBase + 336#64) cover stack
      state1 mem bad rfl (by decide) (by rv_fact) (by rv_fact) (by rv_fact) slot (by region)
      value1).bind ?_
    rintro ⟨_, w, e2⟩ ⟨rfl, T, gone, dropped, state2, kept2, slots2⟩
    dsimp only at state2 kept2 slots2 ⊢
    replace kept2 : Keeps [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] w _ := kept2
    have ⟨host, code, _⟩ := state2.saved
    have ⟨shown, _, prev, _, _, _, _⟩ := state2.here.entries x mem
    have code' := code.chain .findMostWork
    have start : Later p e2 e2 := .refl
    rv_run code' 256 346
    refine leads_pause (known := fun e3 => Changes [(r 2 - 160#64, 8)] e2 e3 ∧
      readLE e3 (r 2 - 160#64) 8 = K.tree.prev x ∧ Later p e2 e3)
      ⟨by region, by rv_fact, by assumption⟩ ?_
    rintro e3 ⟨stores, value3, same⟩
    have state3 := state2.quiet stores (List.forall_mem_singleton.mpr (by region)) same
    have slots3 : readLE e3 (r 2 - 168#64) 8 = readLE heap (r 2 - 168#64) 8 := by rv_fact
    have next := (condemned_below known last rest).1
    refine (ih _ (tall ▸ known.lower x mem next) (condemned_rest known last mem rest) state3 value3
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_fact) rfl).mono ?_
    rintro ⟨_, y, fin⟩ ⟨rfl, W, c2, state4, sub, _, kept, slot4⟩
    dsimp only at state4 sub kept slot4 ⊢
    replace kept : Keeps calm y _ := kept
    have gone (_ : x ≠ z) (y : Word) (inside : y ∈ W.tips.list) : V.key y ≠ x := by
      rw [← state.narrowed.key]
      exact ((dropped.mem y).mp (sub.mem inside)).2
    exact ⟨rfl, W, c2, state4, sub.trans dropped.sub, gone, by dsimp only; rv_keeps,
      slot4.trans slots3⟩

end BtcLean.Impl.ISA.RV64.Chain
