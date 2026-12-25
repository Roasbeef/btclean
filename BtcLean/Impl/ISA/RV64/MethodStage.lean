import BtcLean.Impl.ISA.RV64.MethodKept

/-!
  # A routine that writes objects of its caller on RV64

  A stack method gets the address of a stack object and stores to it. This
  module follows the frame of such a routine from the entry to the return. The
  ranges of the objects stay the same during the run.

  Checked claims:
  * A store to an object keeps the known words of the frame.
  * At the return the caller sees changes only in the objects and in the
    argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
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
  effect : GoSpent H sp (rs ++ L.area sp) cost first m

namespace Stage

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs qs : List (Word × Nat)}
  {sp g o a v base pc ret : Word} {depth d cost more n k j : Nat} {I J : Word → Prop}
  {start first m heap : Memory} {l l' : Fields} {s u : State} {code : Array (BitVec 8)}
  {r : Nat → Word} {post : State → Prop}

/-- Steps that change only the frame. -/
theorem turn (b : Stage p H L rs sp g depth I start first l cost m)
    (h : Kept p H L sp g depth I start m l' more heap) :
    Stage p H L rs sp g depth I start first l' (cost + more) heap where
  kept := h.rebase
  effect := b.effect.trans (h.effect.mono fun r mem => ⟨r, List.mem_append_right _ mem, .refl r⟩)

/-- Some known words are no longer needed. -/
theorem forget (b : Stage p H L rs sp g depth I start first l cost m) (sub : ∀ q ∈ l', q ∈ l) :
    Stage p H L rs sp g depth I start first l' cost m :=
  { b with kept := b.kept.forget sub }

/-- A higher bound for the cost. -/
theorem weaken (b : Stage p H L rs sp g depth I start first l cost m) (le : cost ≤ more) :
    Stage p H L rs sp g depth I start first l more m :=
  { b with effect := b.effect.weaken le }

/-- Steps that change objects which the routine may write, and the `n` bytes
after the saved link. -/
theorem change (b : Stage p H L rs sp g depth I start first l cost m)
    (e : GoSpent H sp (qs ++ [(sp + word 8, n)]) more m heap)
    (sub : ∀ q ∈ qs, ∃ r ∈ rs, Inside q r)
    (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m) (avoid : Avoid l [(8, n)] L.top)
    (fits : 8 + n ≤ L.frame) : Stage p H L rs sp g depth I start first l (cost + more) heap := by
  have low : 8 + n ≤ L.top := by unfold Layout.top; omega
  have place {q : Word × Nat} (mem : q ∈ qs ++ [(sp + word 8, n)]) :
      GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m ∨ q = (sp + word 8, n) :=
    (List.mem_append.mp mem).imp (own q) List.mem_singleton.mp
  refine ⟨⟨e.frame b.kept.frame fun x mine q mem => ?_, .refl, fun q mem => ?_, b.kept.inside⟩,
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
  · obtain ⟨r, one, inner⟩ := sub q mem
    exact ⟨r, List.mem_append_left _ one, inner⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨(sp, L.frame), List.mem_append_right _ (.head _), 8, rfl, fits⟩

/-- Steps that change only objects which the routine may write. -/
theorem step (b : Stage p H L rs sp g depth I start first l cost m)
    (e : GoSpent H sp qs more m heap) (sub : ∀ q ∈ qs, ∃ r ∈ rs, Inside q r)
    (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m) :
    Stage p H L rs sp g depth I start first l (cost + more) heap where
  kept := {
    frame := e.frame b.kept.frame fun x mine q mem => (own q mem).apart x mine
    effect := .refl
    holds := fun q mem => (e.read (b.kept.frame.slot (b.kept.inside q mem)) fun r one =>
      ((own r one).frame b.kept.frame (b.kept.inside q mem)).flip).trans (b.kept.holds q mem)
    inside := b.kept.inside }
  effect := b.effect.trans (e.mono fun q mem => by
    obtain ⟨r, one, inner⟩ := sub q mem
    exact ⟨r, List.mem_append_left _ one, inner⟩)

/-- The return of a callee that changes such objects. -/
theorem visit (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u)
    (e : GoSpent H (u.regs 2) (qs ++ [(u.regs 2 + 8, n)]) more u.mem heap)
    (sub : ∀ q ∈ qs, ∃ r ∈ rs, Inside q r)
    (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m)
    (avoid : Avoid l [(8, n)] L.top) (fits : 8 + n ≤ L.frame) :
    Stage p H L rs sp g depth I start first l (cost + more) heap := by
  rw [at_.run.stack, at_.mem] at e
  exact b.change e sub own avoid fits

/-- The routine stores a word to a part of an object and continues with its
code in place. -/
theorem poke (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m)
    (cover : ∃ r ∈ rs, Inside (o, n) r) (j : Nat) (at_ : a = o + word j) (fits : j + 8 ≤ n)
    (lined : a.toNat % 8 = 0)
    (run : ∀ q, q = storeLE 8 m a v → Stage p H L rs sp g depth I start first l cost q →
      GoSpent H sp [(o, n)] 0 m q → Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m a v⟩ post := by
  subst at_
  have writes : Changes [(o, n)] m (storeLE 8 m (o + word j) v) :=
    .store (List.mem_singleton_self _) fits rfl _ _
  have e := own.spend writes
  have next := b.step e (fun q one => by rwa [List.mem_singleton.mp one])
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
  exact ⟨⟨lined, own.write.field _ _ fits⟩, run _ rfl next e (text.now next.kept.frame)⟩

/-- The changes of the routine as its caller sees them. -/
theorem finish (e : GoEnter p H depth (8 + L.args) base code J start s)
    (b : Stage p H L rs (s.regs 2 - word L.frame) g d I first s.mem l cost m)
    (deep : L.frame ≤ depth) :
    GoSpent H (s.regs 2) (rs ++ [(s.regs 2 + 8, L.args)]) cost s.mem m := by
  refine e.frame.rise (k := L.frame) (by dsimp only; omega) b.effect fun q mem => ?_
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
    ∃ sp, s.regs 2 - word L.frame = sp ∧ Runs base (sp + word L.frame) (s.regs 27) s ∧
      Stage p H L rs sp (s.regs 27) d I start s.mem [] 0 s.mem ∧
      ∀ {l : Fields} {cost : Nat} {t : State},
        Stage p H L rs sp (s.regs 27) d I start s.mem l cost t.mem →
        Runs (s.regs 1) (sp + word L.frame) (s.regs 27) t →
        Back s t ∧ GoSpent H (s.regs 2) (rs ++ [(s.regs 2 + 8, L.args)]) cost s.mem t.mem := by
  have top : s.regs 2 - word L.frame + word L.frame = s.regs 2 := BitVec.sub_add_cancel _ _
  refine ⟨s.regs 2 - word L.frame, rfl, by rw [top]; exact ⟨e.pc, rfl, rfl⟩,
    ⟨.opening e deep even, .refl⟩, fun b run => ⟨?_, b.finish e (by omega)⟩⟩
  exact ⟨run.pc, run.stack.trans top, run.thread⟩

end Stage

end BtcLean.Impl.ISA.RV64.Method
