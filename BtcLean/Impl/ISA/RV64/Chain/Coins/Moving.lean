import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView

/-!
# The memory of a function that moves coins out of a view

The view had the ranges `F` when the function started. Now it has the ranges `F'`, and
the function has the ranges `G`, which are new or came from the view. The function also
changes the ranges `S` of its caller and of its stack.

Checked claims:

* `HandingOver.start`: the state at the start.
* `HandingOver.move`: the state after a call that may hand over blocks of the view.
* `HandingOver.same_ranges`: the order of the ranges of the function has no meaning.
* `HandingOver.away`: the ranges `S` are apart from the view and from the ranges `G`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {missing haveCoin : Word}
  {V : ViewModel missing haveCoin p H} {v : Word}
  {coins coins' : UtxoSet} {S F F' F'' G B T : List (Word × Nat)}
  {spent k : Nat} {m heap out : Memory}

/-- The view at `v` stands for `coins`, and the function has the ranges `G`. -/
structure HandingOver (V : ViewModel missing haveCoin p H) (S : List (Word × Nat)) (v : Word)
    (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) (spent : Nat) (F' G : List (Word × Nat))
    (heap : Memory) : Prop where
  /-- The ranges `S` were in use at the start. -/
  taken : ∀ s ∈ S, H.Owned m s.1 s.2
  /-- They were apart from the view. -/
  off : ∀ s ∈ S, ∀ f ∈ F, Apart f s
  /-- So far only the view, the ranges `S` and new blocks have changed. -/
  step : Through H (V.room v) F S spent m heap
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap
  /-- The ranges of the view and of the function are new or belonged to the view. -/
  grown : Spread H m F (F' ++ G)
  /-- The view. -/
  view : V.holds v coins F' heap
  /-- The two are apart. -/
  gap : ∀ g ∈ G, ∀ f ∈ F', Apart f g

/-- Nothing has happened. -/
theorem HandingOver.start (taken : ∀ s ∈ S, H.Owned m s.1 s.2) (off : ∀ s ∈ S, ∀ f ∈ F, Apart f s)
    (view : V.holds v coins F m) : HandingOver V S v coins F m 0 F [] m :=
  ⟨taken, off, Since.refl.beside fun _ => id, .refl, by rw [List.append_nil]; exact .refl, view,
    by simp⟩

/-- The ranges `S` are apart from the view and from the ranges of the function. -/
theorem HandingOver.away (h : HandingOver V S v coins F m spent F' G heap) :
    ∀ s ∈ S, ∀ f ∈ F' ++ G, Apart f s := fun s mem =>
  h.grown.apart (a := s.1) (n := s.2) (h.taken s mem) (h.off s mem)

/-- The ranges `S` are in use. -/
theorem HandingOver.mine (h : HandingOver V S v coins F m spent F' G heap) : ∀ s ∈ S,
    H.Owned heap s.1 s.2 := fun s mem => h.step.owned (h.taken s mem) (h.off s mem)

/-- A call that may change the view. It hands over the blocks `B`. -/
theorem HandingOver.move (h : HandingOver V S v coins F m spent F' G heap)
    (step : Through H (V.room v) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' (F'' ++ B)) (view : V.holds v coins' F'' out)
    (parts : ∀ q ∈ T, ∃ s ∈ G ++ S, Part q s) (mine : ∀ g ∈ G, H.Owned heap g.1 g.2)
    (gap : ∀ b ∈ B, ∀ f ∈ F'', Apart f b) :
    HandingOver V S v coins' F m (spent + k) F'' (G ++ B) out where
  taken := h.taken
  off := h.off
  step := by
    refine h.step.join (F' := F' ++ G) (T := S) ⟨step.keeps.parts fun q mem => ?_,
      fun x own out => step.used x own (outside_iff.mpr fun f mem =>
        outside_iff.mp out f (List.mem_append_left _ mem)),
      fun a j pos nonzero live out => step.blocks a j pos nonzero live (outside_iff.mpr fun f mem =>
        outside_iff.mp out f (List.mem_append_left _ mem)), step.room⟩ h.grown fun q mem =>
          .inl ⟨q, List.mem_append_right _ mem, .refl⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨q, List.mem_append_left _ (List.mem_append_left _ mem), .refl⟩
    · obtain ⟨s, inside, part⟩ := parts q mem
      refine ⟨s, ?_, part⟩
      rw [List.append_assoc]
      exact List.mem_append_right _ inside
  same := h.same.trans same
  grown := by
    intro x own out
    have now := outside_iff.mp (h.grown x own out)
    have next := outside_iff.mp (grown x (h.step.used x own out) (outside_iff.mpr fun f mem =>
      now f (List.mem_append_left _ mem)))
    refine outside_iff.mpr fun f mem => ?_
    simp only [List.mem_append] at mem now next
    rcases mem with mem | mem | mem
    · exact next f (.inl mem)
    · exact now f (.inr mem)
    · exact next f (.inr mem)
  view := view
  gap := fun g mem f inside => by
    rcases List.mem_append.mp mem with mem | mem
    · exact grown.apart (a := g.1) (n := g.2) (mine g mem) (h.gap g mem) f
        (List.mem_append_left _ inside)
    · exact gap g mem f inside

/-- The order of the ranges of the function has no meaning. -/
theorem HandingOver.same_ranges (h : HandingOver V S v coins F m spent F' G heap)
    (eq : ∀ g, g ∈ B ↔ g ∈ G) : HandingOver V S v coins F m spent F' B heap :=
  { h with
    grown := fun x own out => outside_iff.mpr fun f mem => outside_iff.mp (h.grown x own out) f
      (by simpa only [List.mem_append, eq] using mem)
    gap := fun g mem => h.gap g ((eq g).mp mem) }

/-- A step that leaves the view alone. The function gets the new blocks `B`. -/
theorem HandingOver.beside (h : HandingOver V S v coins F m spent F' G heap)
    (step : Since H [] T k heap out)
    (same : Frozen p heap out) (parts : ∀ q ∈ T, ∃ s ∈ G ++ S, Part q s)
    (mine : ∀ g ∈ G, H.Owned heap g.1 g.2) (new : ∀ b ∈ B, Unused H heap b) :
    HandingOver V S v coins F m (spent + k) F' (G ++ B) out := by
  have own := V.taken h.view
  have clear : ∀ q ∈ [] ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    obtain ⟨s, mem, part⟩ := parts q (by simpa using mem)
    refine (Apart.mono_right ?_ part).symm
    rcases List.mem_append.mp mem with mem | mem
    · exact h.gap s mem f inside
    · exact h.away s mem f (List.mem_append_left _ inside)
  refine h.move (step.beside (V.room_after h.view step same (by simp) clear)) same
    (fun x own' out => outside_iff.mpr fun f mem hit => ?_)
    (V.after h.view step same (by simp) clear) parts mine
      fun b mem f inside => ((new b mem).apart (a := f.1) (n := f.2) (own f inside)).symm
  rcases List.mem_append.mp mem with mem | mem
  · exact outside_iff.mp out f mem hit
  · exact new f mem x hit own'

/-- A larger number of requests. -/
theorem HandingOver.less (h : HandingOver V S v coins F m spent F' G heap) (le : spent ≤ k) :
    HandingOver V S v coins F m k F' G heap :=
  { h with step := h.step.less (fun _ => V.room_less) le }

/-- Room at the start is room now. -/
theorem HandingOver.room {total : Nat} (h : HandingOver V S v coins F m spent F' G heap)
    (all : ∃ k, V.room v m (k + total)) (few : spent + k ≤ total) :
    ∃ k', V.room v heap (k' + k) := by
  obtain ⟨k', all⟩ := all
  refine ⟨k', h.step.room _ (rooms_fewer (fun _ => V.room_less) (n := total - (spent + k)) ?_)⟩
  rwa [show k' + k + spent + (total - (spent + k)) = k' + total by omega]

end BtcLean.Impl.ISA.RV64.Chain
