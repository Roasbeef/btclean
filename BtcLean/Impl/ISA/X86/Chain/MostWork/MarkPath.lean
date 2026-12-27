import BtcLean.Impl.ISA.RV64.Chain.MostWork.MarkPath
import BtcLean.Impl.ISA.X86.Chain.MostWork.DropTip
import BtcLean.Impl.ISA.X86.Chain.MostWork.NoteEntry

/-!
  # The marks on the path down to a failed block in Core on x86-64

  Checked claims:
  * `leads_markPath`: the program marks the entries above a failed block, and it removes them
    from the candidates.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView Condemned KnownBlocks PathDown changes_copy
  changes_frozen condemned_below condemned_rest unmarked)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs x z : Word}
  {K : ChainPlace} {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {g : Flags} {c : Nat}

/-- The state after the loop. The candidates are some of the candidates of `V'`. The entry `x`
is not one of them if it is above the failed block `z`. -/
def MarkedPath (p : Permissions) (H : Heap (UserData p)) (fs : Word) (K : ChainPlace)
    (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView) (z x : Word) (heap : Memory)
    (v : Nat → Word) (fin : Memory) : Prop :=
  ∃ W c, Selecting p H fs K V r m W c fin ∧ W.tips.list.Sublist V'.tips.list ∧
    (x ≠ z → ∀ y ∈ W.tips.list, V.key y ≠ x) ∧ v 4 = r 4 - 168#64 ∧ v 14 = K.state ∧
      Forward v ∧ readLE fin (r 4 - 104#64) 8 = readLE heap (r 4 - 104#64) 8

set_option maxRecDepth 65536 in
/-- The loop goes from the entry in R15 down to the failed block in RBX. -/
theorem leads_markPath (host : Host p lib fs) (cover : TipCover p lib H)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4456#64, 4456))
    (room : ∃ k, H.room m (k + unmarked K V)) (known : KnownBlocks K.tree K.known)
    (last : z ∈ K.known) (path : PathDown K.tree (Condemned K V V' z) z x)
    (state : Selecting p H fs K V r m V' c heap)
    (value : readLE heap (r 4 - 96#64) 8 = x) (u4 : u 4 = r 4 - 168#64) (u3 : u 3 = z)
    (u12 : u 12 = r 4 - 96#64) (u15 : u 15 = x) (u14 : u 14 = K.state)
    (failed : (u 13).setWidth 32 ≠ 0#32) (df : Forward u) :
    Leads p lib ⟨if x = z then coreAMD64FindMostWorkBase + 536#64
        else coreAMD64FindMostWorkBase + 396#64, u, g, heap, fs⟩
      (Reached (coreAMD64FindMostWorkBase + 536#64) fs
        (MarkedPath p H fs K V r m V' z x heap)) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  induction tall : (K.tree.height x).toNat using Nat.strong_induction_on
    generalizing x V' u g heap c with
  | _ n ih =>
  rcases path.split with rfl | ⟨one, rest⟩
  · rw [ite_eq_left rfl]
    exact reached ⟨V', c, state, .refl _, fun ne => absurd rfl ne, u4, u14, df, rfl⟩
  · obtain ⟨mem, other, clean, bad⟩ := id one
    rw [ite_eq_right other]
    refine from_there (leads_noteEntry host cover stack state room mem clean bad value u4 u12 u15
      u14 failed df) ?_
    rintro v g1 e1 ⟨D, key, c1, state1, v4, kept1, df1, slots1⟩
    have ⟨code, _, _, _, _, _, _, _, _, _, set1⟩ := state1.saved
    have copy1 : readLE e1 (r 4 - 104#64) 8 = readLE heap (r 4 - 104#64) 8 := by x_fact
    replace value : readLE e1 (r 4 - 96#64) 8 = x := by x_fact
    clear slots1
    have code' := code.chain .findMostWork
    x_run code'
    refine leads_pause (known := fun e2 => Changes [(r 4 - 176#64, 8)] e1 e2 ∧
      readLE e2 (r 4 - 176#64) 8 = 4143466#64 ∧ readLE e2 (r 4 - 96#64) 8 = x ∧
      readLE e2 (r 4 - 104#64) 8 = readLE heap (r 4 - 104#64) 8)
      ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
    clear code code' value copy1
    rintro e2 ⟨push, ret, value, copy2⟩
    have state2 := state1.quiet host push (changes_frozen (p := user p) push
      (by simpa using by region)) (by region) (by region) (by region)
    clear push state1 set1
    refine from_there (leads_dropTip (H := H) (a := r 4 - 96#64) host cover stack state2 mem bad ret
      (show (4143466#64 : Word).toNat < 2 ^ 47 by decide) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by region) (by region) value) ?_
    rintro w g3 e3 ⟨T, gone, dropped, state3, w4, kept3, df3, slots3⟩
    have ⟨code, _⟩ := state3.saved
    have entry := state3.here.entries x mem
    have shown : Shown (reads p) 8 (x, 152) := entry.shown
    have prev := entry.prev
    have copy3 : readLE e3 (r 4 - 104#64) 8 = readLE heap (r 4 - 104#64) 8 := by x_fact
    clear slots3
    have code' := code.chain .findMostWork
    x_run code' 396 536
    refine leads_pause (known := fun e4 => Changes [(r 4 - 96#64, 8)] e3 e4 ∧
      readLE e4 (r 4 - 96#64) 8 = K.tree.prev x ∧
      readLE e4 (r 4 - 104#64) 8 = readLE heap (r 4 - 104#64) 8)
      ⟨by region, by x_fact, by x_fact⟩ ?_
    clear code code'
    rintro e4 ⟨stores, value4, copy4⟩
    have state4 := state3.quiet host stores (changes_frozen (p := user p) stores
      (by simpa using by region)) (by region) (by region) (by region)
    clear stores
    have next := (condemned_below known last rest).1
    refine (ih _ (tall ▸ known.lower x mem next) (condemned_rest known last mem rest) state4 value4
      (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      rfl).mono ?_
    rintro ⟨_, y, _, fin, _⟩ ⟨rfl, rfl, W, c2, state5, sub, _, y4, y14, df5, slot5⟩
    have gone (_ : x ≠ z) (y : Word) (inside : y ∈ W.tips.list) : V.key y ≠ x := by
      rw [← state.narrowed.key]
      exact ((dropped.mem y).mp (sub.mem inside)).2
    exact ⟨rfl, rfl, W, c2, state5, sub.trans dropped.sub, gone, y4, y14, df5, slot5.trans copy4⟩

end BtcLean.Impl.ISA.X86.Chain
