import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeView
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptParent
import BtcLean.Impl.ISA.X86.Chain.BtcdViewRead

/-!
  # The node of a header in maybeAcceptBlockHeader of btcd on x86-64

  Checked claims:
  * `leads_acceptNode`: the function looks up the block itself. If the index has
    it, the function returns an error for an invalid block and true for a block of
    the header chain. Otherwise it goes on.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (HeaderTree)
open BtcLean.Impl.ISA.RV64.Go 
  (Given HeaderSite IndexAt IndexView TreeAt ViewAt copy_words hashKey statusOf)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {u q : Nat → Word} {m heap : Memory}
  {i v p a w₁ w₂ fs : Word} {g g₀ : Flags} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {n cost e : Nat} {H : Hash256} {h : BlockHeader}
  {out : (Nat → Word) → Memory → Prop} {P : HeaderChainParams}

private theorem two_bits (s : Word) :
    s &&& 12#64 = 0#64 ↔ s &&& 4#64 = 0#64 ∧ s &&& 8#64 = 0#64 := by
  rw [show 12#64 = 4#64 ||| 8#64 from rfl, BitVec.and_or_distrib_left, BitVec.or_eq_zero_iff]

/-- The function returns true and no error. -/
def NodePassed (q : Nat → Word) : Prop := q 0 = 1#64 ∧ q 3 = 0#64 ∧ q 1 = 0#64

set_option maxRecDepth 65536 in
/-- The third stretch of the function looks up the new block. -/
theorem leads_acceptNode (rt : Runtime G) (lib : IndexLibrary G V) (types : BtcdTypes S)
    (parts : Linked G.p BtcdAcceptAMD64.image heap)
    (code : Linked G.p BtcdIndexAMD64.image heap) (views : Linked G.p BtcdViewAMD64.image heap)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 816 + 256) cost)
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (places : HeaderSite G.base S (u 0) i v)
    (index : IndexAt G.base V S i f n) (at_ : TreeAt G.base S f T) (tree : HeaderTree P T)
    (view : ViewAt G.base S v (f (hashKey H)) (T H))
    (st : AcceptState G S u m i v p a cost e q heap)
    (hash : Symbolic.Bytes heap (u 4 + 18446744073709551368#64) h.hash.bytes)
    (word : readLE heap (u 0 + 240#64) 8 = w₁) (word' : readLE heap (u 0 + 248#64) 8 = w₂)
    (cheap : 3 * G.fee ≤ e)
    (broken : ∀ q heap, T h.hash ≠ [] → statusOf S f h.hash &&& 4#64 ≠ 0#64 →
      Refused G m (some 44) q heap → out q heap)
    (descends : ∀ q heap, T h.hash ≠ [] → statusOf S f h.hash &&& 8#64 ≠ 0#64 →
      Refused G m (some 41) q heap → out q heap)
    (known : ∀ q heap, T h.hash ≠ [] → statusOf S f h.hash &&& 12#64 = 0#64 → T h.hash <:+ T H →
      NodePassed q → out q heap) :
    Leads G.p G.lib ⟨0x7a1734#64, q, g, heap, fs⟩
      (AcceptPhase G S u g₀ m fs i v p cost e out 0x7a17d9#64
        fun a heap => a = f (hashKey h.hash) ∧
          (T h.hash ≠ [] → statusOf S f h.hash &&& 12#64 = 0#64 ∧ ¬T h.hash <:+ T H) ∧
          readLE heap (u 0 + 240#64) 8 = w₁ ∧ readLE heap (u 0 + 248#64) 8 = w₂) := by
  have ready₀ := ready
  obtain ⟨mid, now, ⟨chain, header, flags, skip, previous, parent, node⟩, free, free'⟩ := st
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object', _, _⟩ := places
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  delta acceptWrites at now ready
  xgo_resume 248
  xgo_run 229
  refine leads_have (fun heap => Symbolic.Bytes heap (u 4 + 18446744073709551424#64) h.hash.bytes)
    (fun i lt => (copy_words (n := 4) (fun k less => ?_) i (by simpa using lt)).trans
      (hash i lt)) fun hash' => ?_
  · clear * - less
    interval_cases k <;> simp only [Nat.mul_zero, Nat.reduceMul, readMemory, BitVec.add_zero,
      BitVec.add_assoc, addLiterals]
  xgo_run
  xgo_call leads_btcdFindNode (H := h.hash) lib code with q₁ heap ⟨found, free⟩
  · refine hash'.same h.hash.2 ?_
    region
  xgo_run
  have own := at_.chain h.hash
  by_cases none : T h.hash = []
  · rw [ite_eq_left (own.nil_iff.mpr none)]
    refine .done (.inr ⟨rfl, rfl, _, ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl,
      fun some => absurd none some, ?_, ?_⟩)
    all_goals dsimp only
    · xgo_midway
    · go_state
    all_goals first
      | with_reducible assumption
      | simp only [readMemory]
  rw [ite_eq_right (own.nil_iff.not.mpr none)]
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil none
  have own' := own
  rw [eq] at own'
  have shown : Shown (reads G.p) _ _ := own'.1.shown
  have mine := at_.status _ none
  have apart : (statusOf S f h.hash &&& 12#64 = 0#64) ↔
      statusOf S f h.hash &&& 4#64 = 0#64 ∧ statusOf S f h.hash &&& 8#64 = 0#64 := two_bits _
  unfold statusOf at broken descends known apart ⊢
  xgo_run
  xgo_call leads_indexStatus code with q₂ heap ⟨state, free⟩
  xgo_run
  refine leads_branch (fun fine => ?_) fun wrong => ?_
  rotate_left
  · refine (leads_broken (m := m) rt parts types ready₀ ?_ ?_ ?_ ?_).mono
      fun t back => .inl { back with
        out := ⟨back.out.1, back.out.2.1, back.out.2.2.1,
          broken _ _ none ((low_bits _ (by decide)).not.mp wrong) back.out.2.2.2⟩ }
    · xgo_midway
    · go_state
    all_goals first | with_reducible assumption | simp only [readMemory]
  replace fine := (low_bits _ (by decide)).mp fine
  xgo_run
  refine leads_branch (fun fine' => ?_) fun wrong => ?_
  rotate_left
  · refine (leads_descends (m := m) rt parts types ready₀ ?_ ?_ ?_ ?_).mono
      fun t back => .inl { back with
        out := ⟨back.out.1, back.out.2.1, back.out.2.2.1,
          descends _ _ none ((low_bits _ (by decide)).not.mp wrong) back.out.2.2.2⟩ }
    · xgo_midway
    · go_state
    all_goals first | with_reducible assumption | simp only [readMemory]
  replace fine' := (low_bits _ (by decide)).mp fine'
  xgo_run
  xgo_call leads_viewContains (head := x) (rest := l) views with q₃ heap ⟨inside, free'⟩
  have place := at_.on_chain (H' := H) tree eq
  by_cases on : T h.hash <:+ T H
  · rw [ite_eq_left (place.mpr on)] at inside
    refine Leads.mono ?_ fun _ => Or.inl
    xgo_run
    rw [ite_eq_right (by rw [inside]; decide)]
    xgo_run
    xgo_return
    refine ⟨still, ?_, ?_, known _ _ none (apart.mpr ⟨fine, fine'⟩) on ⟨rfl, rfl, rfl⟩⟩
    all_goals simp only [readMemory]
  · rw [ite_eq_right (place.not.mpr on)] at inside
    xgo_run
    rw [ite_eq_left (by rw [inside])]
    refine .done (.inr ⟨rfl, rfl, _, ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl,
      fun _ => ⟨apart.mpr ⟨fine, fine'⟩, on⟩, ?_, ?_⟩)
    all_goals dsimp only
    · xgo_midway
    · go_state
    all_goals first
      | with_reducible assumption
      | simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
