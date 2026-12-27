import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
# A string that is copied from an object outside the strings of the path

`ConnectBlock` copies the reason and the message of the state of a transaction. These strings are
not among the strings that the path has built.

Checked claims:

* `Texts.copyFrom`: the copy constructor adds a string of the same length.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {R bs : List (Word × Nat)}
  {ts : List Text} {sp d e cell : Word} {w : Nat → Word} {m m1 : Memory} {c n : Nat}

/-- A call of the copy constructor of `std::string` for a string that the path has not built. -/
theorem Texts.copyFrom (h : Texts p H R c ts m1 m) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (heaps : lib.Covers (heapLibrary H))
    (string : StringAt p H e n bs m) (small : n + 1 ≤ 57344)
    (clear : ∀ q ∈ bs, Apart (below sp) q ∧ Apart (d, 32) q)
    (sourceTaken : H.Owned m e 32) (sourceGap : Apart (below sp) (e, 32))
    (two : Apart (d, 32) (e, 32))
    (stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272) (stackIn : ∃ r ∈ R, Part (below sp) r)
    (own : Owned p.readable p.writable 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (below sp) (d, 32))
    (source : Owned p.readable p.writable 8 (e, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (room : ∃ j, H.room m (j + 1)) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = d)
    (w11 : w 11 = e) :
    Leads p lib ⟨coreRV64StringCopyBase, w, m⟩
      (Handed H ⟨coreRV64StringCopyBase, w, m⟩ [(d, 32), below sp] fun _ heap =>
        Since H [] [(d, 32), below sp] 1 m heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size = n ∧ Texts p H R (c + 1) (t :: ts) m1 heap) := by
  have part : Part (sp - 4160#64, 4160) (below sp) := by region
  have inner : H.Owned m (sp - 4160#64) 4160 :=
    taken_part (h.step.owned stackTaken) part
  have site : CopySite p H n w m := by
    refine ⟨w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨bs, ?_, fun q block => ?_⟩, small, room⟩
      <;> simp only [w2, w10, w11]
    · region
    · exact inner
    · exact own
    · exact h.step.owned taken
    · exact gap.mono part
    · exact source
    · exact sourceTaken
    · exact sourceGap.mono part
    · exact two
    · exact string
    · exact ⟨(clear q block).1.mono part, (clear q block).2⟩
  refine (leads_stringCopy host code heaps site).mono ?_
  rintro t ⟨back, _, step, more, made, new⟩
  rw [w2, w10] at step
  rw [w10] at made
  have step : Since H [] [(d, 32), below sp] 1 m t.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr part⟩)
  refine ⟨back, step.keeps, step, ⟨d, n, more⟩, rfl, rfl, h.push step ?_ ?_ made new taken
    fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

end BtcLean.Impl.ISA.RV64.Chain
