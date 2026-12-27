import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptParent
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewRead
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeView
import Std.Tactic.BVDecide

/-!
  # A block that btcd knows already on RV64

  The function maybeAcceptBlockHeader looks for the new block in the index. It
  refuses a block that is known to be invalid. It has nothing to do for a block
  on the header chain with the most work.

  Checked claims:
  * `leads_acceptNode`: the function returns in these cases. Otherwise it goes
    on with the node of the block or without one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {u q : Nat → Word} {m heap : Memory}
  {i v p a w₁ w₂ : Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader}
  {n cost e : Nat} {H : Hash256} {h : BlockHeader} {out : (Nat → Word) → Memory → Prop}
  {P : HeaderChainParams}

private theorem two_bits (s : Word) :
    s &&& 12#64 = 0#64 ↔ s &&& 4#64 = 0#64 ∧ s &&& 8#64 = 0#64 := by
  bv_decide

/-- The function returns true and no error. -/
def NodePassed (q : Nat → Word) : Prop := q 10 = 1#64 ∧ q 11 = 0#64 ∧ q 12 = 0#64

set_option maxRecDepth 65536 in
/-- The third stretch of the function looks up the new block. -/
theorem leads_acceptNode (rt : Runtime G) (lib : IndexLibrary G V) (types : BtcdTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (parts : Linked G.p AcceptPart.image heap)
    (code : Linked G.p BtcdIndexRV64.image heap) (views : Linked G.p BtcdViewRV64.image heap)
    (site : AcceptFrame G u i v) (places : HeaderSite G S (u 10) i v)
    (index : IndexAt G V S i f n) (at_ : TreeAt G S f T) (tree : HeaderTree P T)
    (view : ViewAt G S v (f (hashKey H)) (T H)) (st : AcceptState G S u m i v p a cost e q heap)
    (hash : Symbolic.Bytes heap (u 2 + 18446744073709551432#64) h.hash.bytes)
    (word : readLE heap (u 10 + 240#64) 8 = w₁) (word' : readLE heap (u 10 + 248#64) 8 = w₂)
    (cheap : 3 * G.fee ≤ e)
    (broken : ∀ q heap, T h.hash ≠ [] → statusOf S f h.hash &&& 4#64 ≠ 0#64 →
      Refused G m (some 44) q heap → out q heap)
    (descends : ∀ q heap, T h.hash ≠ [] → statusOf S f h.hash &&& 8#64 ≠ 0#64 →
      Refused G m (some 41) q heap → out q heap)
    (known : ∀ q heap, T h.hash ≠ [] → statusOf S f h.hash &&& 12#64 = 0#64 → T h.hash <:+ T H →
      NodePassed q → out q heap) :
    Leads G.p G.lib ⟨0x2d9f8a#64, q, heap⟩
      (AcceptPhase G S u m i v p cost e out 0x2d9fce#64
        fun a heap => a = f (hashKey h.hash) ∧
          (T h.hash ≠ [] → statusOf S f h.hash &&& 12#64 = 0#64 ∧ ¬T h.hash <:+ T H) ∧
          readLE heap (u 10 + 240#64) 8 = w₁ ∧ readLE heap (u 10 + 248#64) 8 = w₂) := by
  obtain ⟨now, top, thread, ⟨back, chain, header, flags, skip, previous, parent, node⟩, free,
    free'⟩ := st
  have site' := site
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃⟩ := site
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := places
  delta acceptWrites at now away
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call leads_btcdFindNode (H := h.hash) lib code with q₁ heap ⟨found, free⟩
  go_run
  have own := at_.chain h.hash
  by_cases none : T h.hash = []
  · rw [ite_eq_left (own.nil_iff.mpr none)]
    refine .done (.inr ⟨rfl, _, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl,
      fun some => absurd none some, ?_, ?_⟩)
    all_goals dsimp only
    · go_state
    all_goals first
      | with_reducible assumption
      | simp only [readMemory]
  rw [ite_eq_right (own.nil_iff.not.mpr none)]
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil none
  have own' := own
  rw [eq] at own'
  have shown := own'.1.shown
  have mine := at_.status _ none
  have apart : (statusOf S f h.hash &&& 12#64 = 0#64) ↔
      statusOf S f h.hash &&& 4#64 = 0#64 ∧ statusOf S f h.hash &&& 8#64 = 0#64 := two_bits _
  unfold statusOf at broken descends known apart ⊢
  go_run
  go_call leads_indexStatus code with q₂ heap ⟨state, free⟩
  · simp only [readMemory]
  go_run
  refine leads_branch (fun fine => ?_) fun wrong => ?_
  rotate_left
  · refine (leads_broken (m := m) rt jumps parts types ?_ site' ?_ ?_ ?_ ?_ ?_).mono
      fun t back => .inl { back with
        out := ⟨back.out.1, back.out.2.1, back.out.2.2.1, broken _ _ none wrong back.out.2.2.2⟩ }
    · go_state
    all_goals first | with_reducible assumption | simp only [↓readPut, readMemory]
  go_run
  refine leads_branch (fun fine' => ?_) fun wrong => ?_
  rotate_left
  · refine (leads_descends (m := m) rt jumps parts types ?_ site' ?_ ?_ ?_ ?_ ?_).mono
      fun t back => .inl { back with
        out := ⟨back.out.1, back.out.2.1, back.out.2.2.1, descends _ _ none wrong back.out.2.2.2⟩ }
    · go_state
    all_goals first | with_reducible assumption | simp only [↓readPut, readMemory]
  go_run
  go_call leads_viewContains (head := x) (rest := l) views with q₃ heap ⟨inside, free'⟩
  · simp only [readMemory]
  have place := at_.on_chain (H' := H) tree eq
  by_cases on : T h.hash <:+ T H
  · rw [ite_eq_left (place.mpr on)] at inside
    refine Leads.mono ?_ fun _ => Or.inl
    go_run
    go_run
    go_return
    refine ⟨still, ?_, ?_, known _ _ none (apart.mpr ⟨fine, fine'⟩) on ⟨rfl, rfl, rfl⟩⟩
    all_goals simp only [readMemory]
  · rw [ite_eq_right (place.not.mpr on)] at inside
    go_run
    refine .done (.inr ⟨rfl, _, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl,
      fun _ => ⟨apart.mpr ⟨fine, fine'⟩, on⟩, ?_, ?_⟩)
    all_goals dsimp only
    · go_state
    all_goals first
      | with_reducible assumption
      | simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
