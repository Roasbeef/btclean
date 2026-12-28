import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveSite
import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionSteps
import BtcLean.Impl.ISA.RV64.Chain.SinceAlso

/-!
  # What stays in place during `ReceivedBlockTransactions`

  The function writes block index entries, the sets of candidates and of changed entries, the map
  of the waiting blocks and the queue. It also calls `TryAddBlockIndexCandidate`, which takes the
  main lock. This module states where the other data lies. The map and the blocks of the queue are
  a list of ranges `X` here.

  Checked claims:
  * `ReceivedSite.kept`: a step that writes the stack, these ranges, the lock or the candidates
    keeps the known entries, the pointer to the active `Chainstate` and the arrival counter.
  * `ReceivedSite.across`: the facts hold after such a step, also when the step added candidates
    or moved blocks of the queue.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The data that `ReceivedBlockTransactions` reads and does not change, and the ranges `X` of its
map and queue. -/
structure ReceivedSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (f g : Word)
    (S : Word × Nat) (K : ChainPlace) (V : ChainView) (X : List (Word × Nat)) (m : Memory) :
    Prop where
  /-- The lock, its code and the pointer to the active `Chainstate`. -/
  site : ActiveSite p lib H f g S K V m
  /-- The pointer is in use. -/
  pointer : H.Owned m (K.chainman + 16#64) 8
  /-- The program may write the arrival counter. -/
  write : Owned p.readable p.writable 4 (K.chainman + 3220#64, 4)
  /-- It is in use. -/
  counter : H.Owned m (K.chainman + 3220#64) 4
  /-- The counter and the pointer are outside the chain selection and the stack. -/
  fixed : ∀ b ∈ selectionParts S K V,
    Apart (K.chainman + 3220#64, 4) b ∧ Apart (K.chainman + 16#64, 8) b
  /-- The lock is not a part of the counter. -/
  locked : Apart (mainLock, 40) (K.chainman + 3220#64, 4)
  /-- The map and the blocks of the queue are in use. -/
  held : ∀ a ∈ X, H.Owned m a.1 a.2
  /-- They are outside the pointer, the counter and the lock. -/
  clear : ∀ a ∈ X, Apart a (K.chainman + 16#64, 8) ∧ Apart a (K.chainman + 3220#64, 4) ∧
    Apart a (mainLock, 40)
  /-- They are outside the chain selection and the stack. -/
  aside : ∀ a ∈ X, ∀ b ∈ selectionParts S K V, Apart a b

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {f g : Word} {S : Word × Nat}
  {K K' : ChainPlace} {V V' : ChainView} {X X' gone Q : List (Word × Nat)} {c : Nat}
  {m heap : Memory}

/-- A step that writes a part of the stack, the ranges `X`, the lock or the candidates keeps the
known entries, the pointer and the counter. -/
theorem ReceivedSite.kept (h : ReceivedSite p lib H f g S K V X m)
    (here : SelectionAt p H S K V m) (step : Since H gone Q c m heap)
    (freed : ∀ r ∈ gone, Anew H X m r)
    (writes : ∀ q ∈ Q, Part q S ∨ q ∈ X ∨ q = (mainLock, 40) ∨
      q ∈ setParts (K.state + 160#64) V.tips.list) :
    (∀ e ∈ K.known, Copy m heap e e 152) ∧
      Copy m heap (K.chainman + 16#64) (K.chainman + 16#64) 8 ∧
      Copy m heap (K.chainman + 3220#64) (K.chainman + 3220#64) 4 := by
  obtain ⟨_, _, _, _, _, s6⟩ := here.below
  obtain ⟨_, _, _, b4, _, _⟩ := here.beside
  have copy {a : Word} {n : Nat} (own : H.Owned m a n) (stack : Apart S (a, n))
      (map : ∀ x ∈ X, Apart x (a, n)) (lock : Apart (mainLock, 40) (a, n))
      (tips : ∀ q ∈ setParts (K.state + 160#64) V.tips.list, Apart q (a, n)) :
      Copy m heap a a n := by
    refine fun _ lt => step.keeps.byte own (fun q mem =>
      Apart.reads (a := q.1) (n := q.2) (r := (a, n)) ?_) lt
    rcases List.mem_append.mp mem with mem | mem
    · exact (freed q mem).apart own map
    rcases writes q mem with part | mem | rfl | mem
    · exact stack.mono part
    · exact map q mem
    · exact lock
    · exact tips q mem
  have entry (e : Word) (mem : e ∈ K.known) : (e, 152) ∈ selectionParts S K V := by
    simp [selectionParts, mem]
  have stack : S ∈ selectionParts S K V := .head _
  refine ⟨fun e mem => ?_, ?_, ?_⟩
  · exact copy (used_part (here.used _ (entry e mem)) .refl) (s6 e mem)
      (fun x inside => h.aside x inside _ (entry e mem)) (h.site.off _ (entry e mem))
      fun q inside => (b4 q inside).2 e mem
  · exact copy h.pointer (h.site.above) (fun x inside => (h.clear x inside).1) h.site.beside
      fun q inside => ((h.fixed q (by simp [selectionParts, inside])).2).symm
  · exact copy h.counter ((h.fixed _ stack).1).symm (fun x inside => (h.clear x inside).2.1)
      h.locked fun q inside => ((h.fixed q (by simp [selectionParts, inside])).1).symm

/-- The facts hold after such a step. The candidates may have new nodes, and the queue may have
new blocks, but not both in one step. -/
theorem ReceivedSite.across (h : ReceivedSite p lib H f g S K V X m)
    (here : SelectionAt p H S K V m) (step : Since H gone Q c m heap) (same : Frozen p m heap)
    (freed : ∀ r ∈ gone, Anew H X m r)
    (writes : ∀ q ∈ Q, Part q S ∨ q ∈ X ∨ q = (mainLock, 40) ∨
      q ∈ setParts (K.state + 160#64) V.tips.list)
    (lock : H.Owned heap mainLock 40) (pointer : H.Owned heap (K.chainman + 16#64) 8)
    (counter : H.Owned heap (K.chainman + 3220#64) 4)
    (state : K'.state = K.state) (chainman : K'.chainman = K.chainman)
    (selection : ∀ b ∈ selectionParts S K' V', b ∈ selectionParts S K V ∨ Unused H m b)
    (parts : ∀ a ∈ X', a ∈ X ∨ Anew H X m a) (held : ∀ a ∈ X', H.Owned heap a.1 a.2)
    (once : (∀ b ∈ selectionParts S K' V', b ∈ selectionParts S K V) ∨ ∀ a ∈ X', a ∈ X) :
    ReceivedSite p lib H f g S K' V' X' heap := by
  have ⟨_, pointed, _⟩ := h.kept here step freed writes
  have locked : H.Owned m mainLock 40 := h.site.taken
  -- A range in use that is apart from the ranges at the start stays apart from the new ones.
  have new {w : Word} {n : Nat} (own : H.Owned m w n) (gap : ∀ x ∈ X, Apart x (w, n))
      (a : Word × Nat) (mem : a ∈ X') : Apart a (w, n) :=
    (parts a mem).elim (gap a) fun fresh => fresh.apart own gap
  have selected (b : Word × Nat) (mem : b ∈ selectionParts S K' V') :
      (Apart (K.chainman + 3220#64, 4) b ∧ Apart (K.chainman + 16#64, 8) b) ∧
        Apart (mainLock, 40) b := by
    rcases selection b mem with old | unused
    · exact ⟨h.fixed b old, h.site.off b old⟩
    · exact ⟨⟨(unused.apart h.counter).symm, (unused.apart h.pointer).symm⟩,
        (unused.apart locked).symm⟩
  rw [← chainman] at pointed pointer counter
  refine
    { site :=
        { code := h.site.code.frozen same
          lock := h.site.lock.frozen same
          taken := lock
          off := fun b mem => (selected b mem).2
          shown := chainman ▸ h.site.shown
          above := chainman ▸ h.site.above
          beside := chainman ▸ h.site.beside
          value := by
            rw [chainman] at pointed ⊢
            rw [state, read_copied pointed]
            exact h.site.value
          alive := state ▸ h.site.alive }
      pointer := pointer
      write := chainman ▸ h.write
      counter := counter
      fixed := fun b mem => chainman ▸ (selected b mem).1
      locked := chainman ▸ h.locked
      held := held
      clear := fun a mem => by
        rw [chainman]
        refine ⟨new h.pointer (fun x inside => (h.clear x inside).1) a mem,
          new h.counter (fun x inside => (h.clear x inside).2.1) a mem,
          new locked (fun x inside => (h.clear x inside).2.2) a mem⟩
      aside := fun a mem b inside => ?_ }
  rcases selection b inside with old | unused
  · exact new (here.used b old) (fun x mine => h.aside x mine b old) a mem
  · rcases once with unchanged | unchanged
    · exact new (here.used b (unchanged b inside))
        (fun x mine => h.aside x mine b (unchanged b inside)) a mem
    · exact (unused.apart (h.held a (unchanged a mem))).symm

end BtcLean.Impl.ISA.RV64.Chain
