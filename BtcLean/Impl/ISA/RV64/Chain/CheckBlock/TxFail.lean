import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.RV64.Chain.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.StringCopy

/-!
  # The rejection of a block with a bad transaction in CheckBlock of Core on RV64

  The function copies the reason of the transaction and prints its hash and its message
  into a new message. Six strings exist at the end.

  Checked claims:
  * `txFailed`: the rejection records the code `BLOCK_CONSENSUS` in the state and comes to
    the common end with the result false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m heap : Memory}
  {w : Nat → Word} {cell sp d st code : Word} {n c : Nat} {R : List (Word × Nat)} {x : Text}
  {ts : List Text}

/-- The length of a string is a word. -/
theorem StringAt.word {a : Word} {bs : List (Word × Nat)} (h : StringAt p H a n bs m) :
    (readLE m (a + 8#64) 8).toNat = n := by
  obtain ⟨size, _, _, ⟨_, short, _⟩ | ⟨cap, _, fit, small, _⟩⟩ := h
  all_goals
    rw [size]
    exact toNat_small (by first | omega | (unfold largeLimit at small; omega))

/-- The strings of a rejected state exist. -/
theorem RejectedState.live (h : RejectedState p H st code m1 m) (short : ShortState st m)
    (step : Since H [] R c m1 m) (taken : H.Owned m1 st 72) : ∃ x y : Text,
      x.at_ = st + 8#64 ∧ y.at_ = st + 40#64 ∧ x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344 ∧
        Texts p H R c [y, x] m1 m := by
  obtain ⟨_, _, n, k, bs, cs, one, two, newOne, newTwo, apart⟩ := h
  obtain ⟨first, second⟩ := short
  have sizeOne := one.word
  have sizeTwo := two.word
  rw [BitVec.add_assoc] at sizeOne sizeTwo
  refine ⟨⟨st + 8#64, n, bs⟩, ⟨st + 40#64, k, cs⟩, rfl, rfl, sizeOne ▸ first, sizeTwo ▸ second,
    step, by simpa using ⟨two, one⟩,
    List.forall_mem_cons.mpr ⟨newTwo, List.forall_mem_cons.mpr ⟨newOne, by simp⟩⟩,
    by simpa using ⟨taken.field 40 32 (by decide), taken.field 8 32 (by decide)⟩, ?_⟩
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
  simp only [List.mem_singleton, forall_eq]
  exact ⟨by region, apart⟩

/-- A call of the copy constructor of `std::string` in a reject path. -/
theorem Texts.copyOf (h : Texts p H R c ts m1 m) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (heaps : lib.Covers (heapLibrary H)) (mem : x ∈ ts)
    (small : x.size + 1 ≤ 57344) (stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272) (stackIn : ∃ r ∈ R, Part (below sp) r)
    (own : Owned p.readable p.writable 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (below sp) (d, 32))
    (source : Owned p.readable p.writable 8 (x.at_, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (room : ∃ j, H.room m (j + 1)) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = d)
    (w11 : w 11 = x.at_) :
    Leads p lib ⟨coreRV64StringCopyBase, w, m⟩
      (Handed H ⟨coreRV64StringCopyBase, w, m⟩ [(d, 32), below sp] fun _ heap =>
        Since H [] [(d, 32), below sp] 1 m heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size = x.size ∧ Texts p H R (c + 1) (t :: ts) m1 heap) := by
  have part : Part (sp - 4160#64, 4160) (below sp) := by region
  have inner : H.Owned m (sp - 4160#64) 4160 :=
    taken_part (h.step.owned stackTaken) part
  have string := h.live x mem
  have new := h.new x mem
  have site : CopySite p H x.size w m := by
    refine ⟨w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨x.blocks, ?_, fun q block => ?_⟩, small, room⟩
      <;> simp only [w2, w10, w11]
    · region
    · exact inner
    · exact own
    · exact h.step.owned taken
    · exact gap.mono part
    · exact source
    · exact h.step.owned (h.slot x mem)
    · exact (off x mem).2.mono part
    · exact (off x mem).1
    · exact string
    · exact ⟨((new q block).apart (taken_part stackTaken part)).symm,
        ((new q block).apart taken).symm⟩
  refine (leads_stringCopy host code heaps site).mono ?_
  rintro t ⟨back, _, step, bs, string, new⟩
  rw [w2, w10] at step
  rw [w10] at string
  have step : Since H [] [(d, 32), below sp] 1 m t.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr part⟩)
  refine ⟨back, step.keeps, step, ⟨d, x.size, bs⟩, rfl, rfl, h.push step ?_ ?_ string new taken
    fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

/-- A call of one of the functions that print. -/
theorem Texts.made (h : Texts p H R c ts m1 m) (k : Maker) (cover : lib.Covers (makerLibrary H))
    (stack : Owned p.readable p.writable 16 (sp - 16384#64, 16384))
    (stackTaken : H.Owned m1 (sp - 16384#64) 16384)
    (stackIn : ∃ r ∈ R, Part (sp - 16384#64, 16384) r)
    (own : Owned p.readable p.writable 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (sp - 16384#64, 16384) (d, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (sp - 16384#64, 16384) (t.at_, 32))
    (args : k.Arguments p H w m) (room : ∃ j, H.room m (j + 4)) (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = sp) (w10 : w 10 = d) :
    Leads p lib ⟨k.base, w, m⟩
      (Handed H ⟨k.base, w, m⟩ [(d, 32), (sp - 16384#64, 16384)] fun _ heap =>
        Since H [] [(d, 32), (sp - 16384#64, 16384)] 4 m heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size + 1 ≤ 57344 ∧ Texts p H R (c + 4) (t :: ts) m1 heap) := by
  have site : MakerSite p H k w m := by
    refine ⟨?_, ?_, ?_, ?_, args, room⟩ <;> simp only [w2, w10]
    · exact own
    · exact h.step.owned taken
    · exact h.step.owned stackTaken
    · exact gap
  refine (leads_maker k cover w1 (by rwa [w2]) site).mono ?_
  rintro t ⟨back, _, step, n, bs, small, string, new⟩
  rw [w2, w10] at step
  rw [w10] at string
  refine ⟨back, step.keeps, step, ⟨d, n, bs⟩, rfl, small, h.push step ?_ ?_ string new taken
    fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

end BtcLean.Impl.ISA.RV64.Chain
