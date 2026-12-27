import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # Storing the text of a string in Core on RV64

  The constructor and the assignment of `std::string` first choose a place for
  the text, then copy the text, and at last store the length and a zero byte.

  Checked claims:
  * `Storing.short`, `Storing.block`: the place inside the object and the
    place in a new block.
  * `Storing.write`: the copy.
  * `Storing.finish`: the finished string.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {m mid heap out : Memory} {a b d : Word}
  {n c k cap : Nat} {s q : Word × Nat}

/-- The function has a place `d` for `n` bytes and a zero byte of the string at `a`.
Since the memory `m` it has changed the object, the stack `s`, the place, and no
other bytes in use. -/
def Storing (p : Permissions) (H : Heap (Data p)) (a : Word) (s : Word × Nat) (n c : Nat)
    (d : Word) (m heap : Memory) : Prop :=
  ∃ mid bs, Since H [] [(a, 32), s] c m mid ∧ TextPlace p H a n d bs mid ∧
    readLE mid a 8 = d ∧ (∀ b ∈ bs, Unused H m b) ∧ Changes [(d, n + 1), s] mid heap

/-- The place inside the object. -/
theorem Storing.short (step : Since H [] [(a, 32), s] c m heap) (short : n ≤ 15)
    (ptr : readLE heap a 8 = a + 16#64) : Storing p H a s n c (a + 16#64) m heap :=
  ⟨heap, [], step, .inl ⟨rfl, short, rfl⟩, ptr, by simp, .refl⟩

/-- The place in a new block. -/
theorem Storing.block (step : Since H [] [(a, 32), s] 0 m mid)
    (grant : H.Grant [q] mid out (cap + 1) d) (part : Part q s) (taken : H.Owned m a 32)
    (stores : Changes [(a, 32)] out heap) (fit : n ≤ cap) (small : cap + 1 ≤ largeLimit)
    (ptr : readLE heap a 8 = d) (room : readLE heap (a + 16#64) 8 = BitVec.ofNat 64 cap) :
    Storing p H a s n (units (cap + 1)) d m heap := by
  have new : Unused H m (d, cap + 1) := (unused_grant grant).since step
  have next : Since H [] [(a, 32), s] (units (cap + 1)) m out :=
    (step.trans (.grant grant) (by simp) (by simpa using .inl (.inr part))).less (by omega)
  have mine : ∀ b ∈ [(a, 32)], H.Owned out b.1 b.2 := by simpa using next.owned taken
  refine ⟨heap, [(d, cap + 1)], (next.trans (Since.changes stores mine) (by simp)
    (by simpa using .inl (.inl .refl))).less (le_refl _), .inr ⟨cap, rfl, fit, small, room,
    grant.nonzero, ⟨⟨Nat.mod_one _, grant.fits.le, fun i lt =>
      (H.usable _ _ (grant.fresh i lt)).1⟩, grant.fits.le,
      fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩, ?_, new.apart taken⟩, ptr,
    by simpa using new, .refl⟩
  rw [(Heap.same stores mine).2.1]
  exact grant.live

/-- The program may write the text. -/
theorem Storing.own (h : Storing p H a s n c d m heap)
    (object : Owned p.readable p.writable 8 (a, 32)) :
    Owned p.readable p.writable 1 (d, n + 1) := by
  obtain ⟨_, _, _, place, _⟩ := h
  exact place.own object

/-- The place is apart from ranges that were in use and are not in the object. -/
theorem Storing.clear (h : Storing p H a s n c d m heap) (own : H.Owned m b k)
    (gap : Apart (b, k) (a, 32)) : Apart (b, k) (d, n + 1) := by
  obtain ⟨_, _, _, place, _, new, _⟩ := h
  exact place.gap (s := (b, k)) new own gap

/-- The place is behind the pointer and the length. -/
theorem Storing.behind (h : Storing p H a s n c d m heap) : Apart (d, n + 1) (a, 16) := by
  obtain ⟨_, _, _, place, _⟩ := h
  exact place.behind

/-- The pointer leads to the place. -/
theorem Storing.ptr (h : Storing p H a s n c d m heap) (gap : Apart s (a, 32)) :
    readLE heap a 8 = d := by
  obtain ⟨mid, _, _, place, ptr, _, old⟩ := h
  have : Copy mid heap a a 8 := changes_copy old (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨place.behind.mono_right (.head (by decide)), gap.mono_right (.head (by decide))⟩)
  rw [← ptr]
  rv_fact

/-- Other bytes in use have their old values. -/
theorem Storing.copy (h : Storing p H a s n c d m heap) (own : H.Owned m b k)
    (one : Apart (a, 32) (b, k)) (two : Apart s (b, k)) : Copy m heap b b k := by
  have clear := h.clear own one.symm
  obtain ⟨mid, _, step, _, _, _, old⟩ := h
  refine copy_trans (changes_copy old ?_) (step.copy own ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨clear.symm, two⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨one, two⟩

/-- The text may change. -/
theorem Storing.write (h : Storing p H a s n c d m heap) (new : Changes [(d, k), q] heap out)
    (fit : k ≤ n + 1) (part : Part q s) : Storing p H a s n c d m out := by
  obtain ⟨mid, bs, step, place, ptr, fresh, old⟩ := h
  refine ⟨mid, bs, step, place, ptr, fresh, old.trans (changes_parts new ?_)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    forall_eq_or_imp, forall_eq]
  exact ⟨.inl (.head fit), .inr part⟩

/-- The length and the zero byte complete the string. -/
theorem Storing.finish (h : Storing p H a s n c d m heap) (taken : H.Owned m a 32)
    (stack : H.Owned m s.1 s.2) (gap : Apart s (a, 32))
    (stores : Changes [(a + 8#64, 8), (d + BitVec.ofNat 64 n, 1)] heap out)
    (size : readLE out (a + 8#64) 8 = BitVec.ofNat 64 n) :
    Since H [] [(a, 32), s] c m out ∧ ∃ bs, StringAt p H a n bs out ∧ ∀ b ∈ bs, Unused H m b := by
  obtain ⟨mid, bs, step, place, ptr, new, old⟩ := h
  have all : Changes [(a + 8#64, 8), (d, n + 1), s] mid out := by
    refine (changes_parts old ?_).trans (changes_parts stores ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inr (.inl .refl), .inr (.inr .refl)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl .refl, .inr (.inl (part_slice (by omega)))⟩
  obtain ⟨step, string⟩ := place.finish step ptr new (step.owned taken) (step.owned stack) gap all
    size
  exact ⟨step, bs, string, new⟩

end BtcLean.Impl.ISA.RV64.Chain
