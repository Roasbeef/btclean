import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts
import BtcLean.Impl.ISA.X86.Chain.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.StringCopy

/-!
  # The strings of a printed message in Core on x86-64

  A reject path that prints a message copies strings and calls functions outside the proof
  that build strings. As in `Reject.lean`, a call stores the return address below the stack
  pointer `sp` of the function, and `old` is the memory before that store.

  Checked claims:
  * `leads_copyText`: a call of the copy constructor adds a string.
  * `leads_madeText`: so does a call of one of the functions that print.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding CopySite Handed MakerSite Source leads_maker
  leads_stringCopy makerLibrary
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m1 old m : Memory}
  {w : Nat → Word} {f : Flags} {fs sp d e : Word} {c k : Nat} {R : List (Word × Nat)} {x : Text}
  {ts : List Text}

/-- The store of the return address leaves the strings alone. -/
private theorem pushed (push : Changes [(sp - 8#64, 8)] old m) (h : Texts (user p) H R c ts m1 old)
    (large : 8 ≤ k) (fits : k < 2 ^ 63) (taken : H.Owned m1 (sp - BitVec.ofNat 64 k) k)
    (inside : ∃ r ∈ R, Part (sp - BitVec.ofNat 64 k, k) r)
    (off : ∀ t ∈ ts, Apart (sp - BitVec.ofNat 64 k, k) (t.at_, 32)) :
    Since H [] [(sp - BitVec.ofNat 64 k, k)] 0 old m ∧ Texts (user p) H R c ts m1 m := by
  have part : Part (sp - 8#64, 8) (sp - BitVec.ofNat 64 k, k) := by
    have := part_slice (a := sp - BitVec.ofNat 64 k) (o := k - 8) (k := 8) (n := k) (by omega)
    rwa [show sp - BitVec.ofNat 64 k + BitVec.ofNat 64 (k - 8) = sp - 8#64 by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega] at this
  have step : Since H [] [(sp - BitVec.ofNat 64 k, k)] 0 old m := by
    refine (Since.changes push ?_).parts ?_
    · simpa using taken_part (h.step.owned taken) part
    · simpa using part
  exact ⟨step, h.quiet step (by simpa using inside) (by simpa using off)⟩

section
variable (link : Canonical (readLE m (w 4) 8)) (df : Forward w) (w4 : w 4 = sp - 8#64)
  (push : Changes [(sp - 8#64, 8)] old m) (h : Texts (user p) H R c ts m1 old)
  (own : Owned (reads p) (writes p) 8 (d, 32)) (taken : H.Owned m1 d 32)
  (inside : ∃ r ∈ R, Part (d, 32) r) (w7 : w 7 = d)

include link df w4 push h own taken inside w7

/-- A call of the copy constructor of `std::string` in a reject path. -/
theorem leads_copyText (host : Host p lib fs) (linked : Linked p CoreBlockAMD64.image m)
    (heaps : lib.Covers (heapLibrary (native H))) (mem : x ∈ ts) (x1 : x.at_ = e)
    (small : x.size + 1 ≤ 57344) (stack : Owned (reads p) (writes p) 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272) (stackIn : ∃ r ∈ R, Part (below sp) r)
    (gap : Apart (below sp) (d, 32)) (source : Owned (reads p) (writes p) 8 (e, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (room : ∃ j, H.room old (j + 1)) (w6 : w 6 = e) :
    Leads p lib ⟨coreAMD64StringCopyBase, w, f, m, fs⟩
      (Handed H ⟨coreAMD64StringCopyBase, w, f, m, fs⟩ [(d, 32), below sp] fun _ heap =>
        Since H [] [(d, 32), below sp] 1 old heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size = x.size ∧
          Texts (user p) H R (c + 1) (t :: ts) m1 heap) := by
  subst x1
  obtain ⟨before, h⟩ := pushed (k := 4272) push h (by decide) (by decide) stackTaken stackIn
    fun t mem => (off t mem).2
  have part : Part (w 4 - 4152#64, 4160) (below sp) := by
    rw [w4]
    region
  have new := h.new x mem
  have site : CopySite p H x.size w m := by
    refine ⟨link, df, ?_, ?_, taken_part (h.step.owned stackTaken) part, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ⟨x.blocks, ?_, fun q block => ?_⟩, small, before.left (d := 1) (by simpa using room)⟩
      <;> try simp only [w7, w6]
    · rw [w4]
      region
    · rw [w4]
      region
    · exact own
    · exact h.step.owned taken
    · exact gap.mono part
    · exact source
    · exact h.step.owned (h.slot x mem)
    · exact (off x mem).2.mono part
    · exact (off x mem).1
    · exact h.live x mem
    · exact ⟨((new q block).apart (taken_part stackTaken part)).symm,
        ((new q block).apart taken).symm⟩
  refine (leads_stringCopy host site linked heaps).mono ?_
  rintro s ⟨back, _, step, bs, string, fresh⟩
  rw [w7] at step string
  have step : Since H [] [(d, 32), below sp] 1 m s.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr (.trans (.head (by decide)) part)⟩)
  refine ⟨back, step.keeps, (before.parts (by simpa using .inr .refl)).trans step (by simp)
    (fun q mem => .inl ⟨q, mem, .refl⟩), ⟨d, x.size, bs⟩, rfl, rfl, h.push step ?_ ?_ string fresh
    taken fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

/-- A call of one of the functions that print. -/
theorem leads_madeText (a : Maker) (cover : lib.Covers (makerLibrary H))
    (stack : Owned (reads p) (writes p) 16 (sp - 16400#64, 16400))
    (stackTaken : H.Owned m1 (sp - 16400#64) 16400)
    (stackIn : ∃ r ∈ R, Part (sp - 16400#64, 16400) r)
    (gap : Apart (sp - 16400#64, 16400) (d, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (sp - 16400#64, 16400) (t.at_, 32))
    (args : MakerArguments p H w m a) (room : ∃ j, H.room old (j + 4)) :
    Leads p lib ⟨makerBase a, w, f, m, fs⟩
      (Handed H ⟨makerBase a, w, f, m, fs⟩ [(d, 32), (sp - 16400#64, 16400)] fun _ heap =>
        Since H [] [(d, 32), (sp - 16400#64, 16400)] 4 old heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size + 1 ≤ 57344 ∧
          Texts (user p) H R (c + 4) (t :: ts) m1 heap) := by
  obtain ⟨before, h⟩ := pushed (k := 16400) push h (by decide) (by decide) stackTaken stackIn
    fun t mem => (off t mem).2
  have part : Part (w 4 - 16384#64, 16384) (sp - 16400#64, 16400) := by
    rw [w4]
    region
  have site : MakerSite p H a w m := by
    refine ⟨?_, ?_, taken_part (h.step.owned stackTaken) part, ?_, args,
      before.left (d := 4) (by simpa using room)⟩ <;> simp only [w7]
    · exact own
    · exact h.step.owned taken
    · exact gap.mono part
  refine (leads_maker a cover link df ?_ ?_ site).mono ?_
  · rw [w4]
    region
  · rw [w4]
    region
  rintro s ⟨back, _, step, n, bs, small, string, fresh⟩
  rw [w7] at step string
  have step : Since H [] [(d, 32), (sp - 16400#64, 16400)] 4 m s.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr part⟩)
  refine ⟨back, step.keeps, (before.parts (by simpa using .inr .refl)).trans step (by simp)
    (fun q mem => .inl ⟨q, mem, .refl⟩), ⟨d, n, bs⟩, rfl, small, h.push step ?_ ?_ string fresh
    taken fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

end

end BtcLean.Impl.ISA.X86.Chain
