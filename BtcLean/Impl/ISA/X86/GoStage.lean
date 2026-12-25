import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.X86.GoInputs

/-!
  # A Go routine that writes objects of its caller on x86-64

  A routine may get the address of a record that belongs to its caller and
  store to it. This module follows the frame of such a routine from the entry
  to the return. The ranges of the records stay the same during the run.

  Checked claims:
  * A store to a record keeps the known words of the frame.
  * At the return the caller sees changes only in the records and in the
    argument slots.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine with the frame at `sp` between two calls. The memory `first` is
the one at its entry, and the routine may also write the ranges `rs`. -/
structure Stage (p : Permissions) (H : GoHeap) (L : Layout) (rs : List (Word × Nat)) (sp g : Word)
    (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat)
    (m : Memory) : Prop where
  /-- The frame and its known words. A block states its changes from here. -/
  kept : Kept p H L sp g depth I start m l 0 m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (rs ++ L.area sp) cost first m

/-- A word that no step of the routine changes. -/
theorem Kept.word {p : Permissions} {H : GoHeap} {L : Layout} {sp g a : Word} {depth cost k : Nat}
    {I : Word → Prop} {start first m : Memory} {l : Fields}
    (h : Kept p H L sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first a k) : readLE m a k = readLE first a k := by
  simpa using h.load source 0 k (by omega)

/-- The routine writes only its frame, so a slice is not among its changes. -/
theorem Kept.clear {p : Permissions} {H : GoHeap} {L : Layout} {sp g a : Word}
    {depth cost k : Nat} {I : Word → Prop} {start first m heap : Memory} {l : Fields}
    (h : Kept p H L sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ heap a k) : Clear (L.area sp) a k := fun r mem => by
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simpa [word] using h.frame.held.apart (off := 0) source.2.2
      (show 0 + L.frame ≤ L.top by unfold Layout.top; omega)
  exact h.frame.held.apart source.2.2 (show L.frame + 8 + L.args ≤ L.top from le_rfl)

namespace Stage

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs qs : List (Word × Nat)}
  {sp g o a v x base pc fs ret : Word} {depth d cost more n k j : Nat} {I J : Word → Prop}
  {start first m heap : Memory} {l l' : Fields} {s t u : State} {code : Array (BitVec 8)}
  {r : Nat → Word} {f : Flags} {post : State → Prop}

/-- Steps that change only the frame. -/
theorem turn (b : Stage p H L rs sp g depth I start first l cost m)
    (h : Kept p H L sp g depth I start m l' more heap) :
    Stage p H L rs sp g depth I start first l' (cost + more) heap where
  kept := h.rebase
  effect := b.effect.trans (h.effect.mono fun r mem => ⟨r, List.mem_append_right _ mem, .refl r⟩)

/-- The current memory can serve as the one at the entry. -/
theorem rebase (b : Stage p H L rs sp g depth I start first l cost m) :
    Stage p H L rs sp g depth I start m l 0 m := ⟨b.kept, .refl⟩

/-- The steps before a rebase and those after it. -/
theorem join (b : Stage p H L rs sp g depth I start first l cost m)
    (c : Stage p H L rs sp g depth I start m l' more heap) :
    Stage p H L rs sp g depth I start first l' (cost + more) heap :=
  ⟨c.kept, b.effect.trans c.effect⟩

/-- Some known words are no longer needed. -/
theorem forget (b : Stage p H L rs sp g depth I start first l cost m) (sub : ∀ q ∈ l', q ∈ l) :
    Stage p H L rs sp g depth I start first l' cost m :=
  { b with kept := b.kept.forget sub }

/-- A higher bound for the cost. -/
theorem weaken (b : Stage p H L rs sp g depth I start first l cost m) (le : cost ≤ more) :
    Stage p H L rs sp g depth I start first l more m :=
  { b with effect := b.effect.weaken le }

/-- Steps that change records which the routine may write, and the first `n`
bytes of its frame. -/
theorem change (b : Stage p H L rs sp g depth I start first l cost m)
    (e : GoEffect p writerAssert H sp (qs ++ [(sp, n)]) more m heap) (sub : ∀ q ∈ qs, q ∈ rs)
    (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m) (avoid : Avoid l [(0, n)] L.top)
    (fits : n ≤ L.frame) : Stage p H L rs sp g depth I start first l (cost + more) heap := by
  have low : 0 + n ≤ L.top := by unfold Layout.top; omega
  have zero : sp + word 0 = sp := BitVec.add_zero sp
  have place {q : Word × Nat} (mem : q ∈ qs ++ [(sp, n)]) :
      GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m ∨ q = (sp + word 0, n) := by
    rw [zero]
    exact (List.mem_append.mp mem).imp (own q) List.mem_singleton.mp
  refine ⟨⟨b.kept.frame.after e fun x mine q mem => ?_, .refl, fun q mem => ?_, b.kept.inside⟩,
    b.effect.trans (e.mono fun q mem => ?_)⟩
  · rcases place mem with own | rfl
    · exact own.apart x mine
    exact b.kept.frame.spare low x mine
  · refine (e.read (b.kept.frame.slot (b.kept.inside q mem)) fun r one => ?_).trans
      (b.kept.holds q mem)
    rcases place one with own | rfl
    · exact (own.frame b.kept.frame (b.kept.inside q mem)).flip
    exact b.kept.frame.clear ((avoid q mem).2 _ (.head _)).2 (b.kept.inside q mem) low
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨q, List.mem_append_left _ (sub q mem), .refl q⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨(sp, L.frame), List.mem_append_right _ (.head _), 0, zero.symm, by
    dsimp only
    omega⟩

/-- Steps that change only records which the routine may write. -/
theorem step (b : Stage p H L rs sp g depth I start first l cost m)
    (e : GoEffect p writerAssert H sp qs more m heap) (sub : ∀ q ∈ qs, q ∈ rs)
    (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m) :
    Stage p H L rs sp g depth I start first l (cost + more) heap :=
  b.change (n := 0) (e.mono fun q mem => ⟨q, List.mem_append_left _ mem, .refl q⟩) sub own
    (fun q mem => ⟨b.kept.inside q mem, fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨Nat.zero_le _, .inl (Nat.zero_le _)⟩⟩) (Nat.zero_le _)

/-- The return of a callee that changes such records. -/
theorem visit (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) (qs ++ [(u.regs 4 + 8, n)]) more u.mem heap)
    (sub : ∀ q ∈ qs, q ∈ rs) (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    GoEffect p writerAssert H sp (qs ++ [(sp, n)]) more m heap ∧
      Stage p H L rs sp g depth I start first l (cost + more) heap := by
  rw [at_.up] at e
  have e := at_.effect b.kept.frame deep e fun r mem => .inr ⟨r, mem, .refl r⟩
  exact ⟨e, b.change e sub own avoid fits⟩

/-- The routine stores a word to a record and continues with its code in
place. -/
theorem store (user : Canonical p) (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m)
    (mem : (o, n) ∈ rs) (j k : Nat) (at_ : a = o + word j) (fits : j + k ≤ n)
    (run : ∀ q, q = storeLE k m a v → Stage p H L rs sp g depth I start first l cost q →
      GoEffect p writerAssert H sp [(o, n)] 0 m q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m a v, fs⟩ post := by
  subst at_
  have writes : Changes [(o, n)] m (storeLE k m (o + word j) v) :=
    .store (List.mem_singleton_self _) fits rfl _ _
  have e : GoEffect p writerAssert H sp [(o, n)] 0 m (storeLE k m (o + word j) v) :=
    own.own (List.mem_singleton_self _) writes
  have next := b.step e (fun q one => by rwa [List.mem_singleton.mp one])
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
  exact ⟨user.write (own.write.field _ _ fits), run _ rfl next e (text.now next.kept.frame)⟩

/-- The routine may write more records than it does. -/
theorem widen (b : Stage p H L rs sp g depth I start first l cost m) (sub : ∀ r ∈ rs, r ∈ qs) :
    Stage p H L qs sp g depth I start first l cost m where
  kept := b.kept
  effect := b.effect.mono fun r mem => ⟨r, List.mem_append.mpr
    ((List.mem_append.mp mem).imp_left (sub r)), .refl r⟩

/-- The changes of the routine as its caller sees them. -/
theorem finish (e : GoEnter p H depth (8 + L.args) base code J start s)
    (b : Stage p H L rs (s.regs 4 - word L.frame) g d I first s.mem l cost m)
    (deep : L.frame ≤ depth) :
    GoEffect p writerAssert H (s.regs 4) (rs ++ [(s.regs 4 + 8, L.args)]) cost s.mem m := by
  refine e.frame.lift (k := L.frame) (by dsimp only; omega) b.effect fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr ⟨q, List.mem_append_left _ mem, .refl q⟩
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_append_right _ (.head _), ?_⟩
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact .refl _

/-- The frame of a routine from its entry to its return. -/
theorem place (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0) :
    ∃ sp, s.regs 4 - word L.frame = sp ∧ Runs base (sp + word L.frame) (s.regs 14) s ∧
      Stage p H L rs sp (s.regs 14) d I start s.mem [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0
        s.mem ∧
      ∀ {l : Fields} {cost : Nat} {t : State},
        Stage p H L rs sp (s.regs 14) d I start s.mem l cost t.mem →
        Runs (readLE s.mem (s.regs 4) 8) (sp + word (L.frame + 8)) (s.regs 14) t →
        Back s t ∧
          GoEffect p writerAssert H (s.regs 4) (rs ++ [(s.regs 4 + 8, L.args)]) cost s.mem
            t.mem := by
  have top : s.regs 4 - word L.frame + word L.frame = s.regs 4 := BitVec.sub_add_cancel _ _
  refine ⟨s.regs 4 - word L.frame, rfl, by rw [top]; exact e.run,
    ⟨.opening e deep even, .refl⟩, fun b run => ⟨?_, b.finish e (by omega)⟩⟩
  rwa [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, ← word, top] at run

end Stage

end BtcLean.Impl.ISA.X86
