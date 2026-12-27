import BtcLean.Impl.ISA.Core.CacheLocs
import BtcLean.Impl.ISA.RV64.CacheInsertEnter

/-!
  # What the insertion into Core's signature cache keeps on RV64

  Between two moves the frame has the places of the current entry and pointers
  to its words. Every entry of the table and the current entry meet the
  condition of the cache.

  Checked claims:
  * These facts survive writes to other parts of the frame and to the marks,
    the ages, the counter and the lock.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open ShaReply (argument)
open StackBlock (Within spots)

/-- The facts that hold between two moves. -/
structure Held (T : CacheTable) (P : List UInt8 → Prop) (sp : Word) (m : Memory) : Prop where
  /-- The places of the current entry. -/
  locs : Locs T.size (sp + 136#64) 8 m
  /-- The pointers to the last six words of the current entry. -/
  links : ∀ k < 6, readLE m (sp + word (8 * k)) 8 = sp + (328#64 + word (4 * k))
  /-- Every entry of the table meets the condition. -/
  sound : T.Sound P m
  /-- So does the current entry. -/
  entry : P (argument m (sp + 320#64) 32#64)

/-- The ranges of the table without the entries. -/
abbrev side (T : CacheTable) : List (Word × Nat) := [T.counter, T.lock, T.markRange, T.epochRange]

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {m heap : Memory} {P : List UInt8 → Prop} {os qs : List (Word × Nat)}

/-- The code may change these ranges. -/
theorem side_moving : ∀ x ∈ side T, x ∈ T.moving := by
  simp [side, CacheTable.moving]

/-- A part of the stack block that the changed ranges miss. -/
theorem clearFrame (w : World p frame.zone sp T I cell guard m) (o : Word) (n : Nat)
    (sub : ∀ q ∈ qs, q ∈ T.moving) (fit : (o - frame.zone.1).toNat + n ≤ frame.zone.2)
    (miss : ∀ r ∈ os, ∀ i : Fin n, r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat) :
    Clear (spots sp os ++ qs) (sp + o) n := by
  intro x mem
  rcases List.mem_append.mp mem with mem | mem
  · exact StackBlock.clearSpot sp o n miss x mem
  · have away := (w.moves x (sub x mem)).2
    exact (away.clear (os := [(o, n)]) (by simpa [Within] using fit) (sp + o, n)
      (by simp [spots])).flip

/-- The changed ranges miss the entries. -/
theorem clearSlots (w : World p frame.zone sp T I cell guard m) (small : Within frame.zone os)
    (sub : ∀ q ∈ qs, q ∈ side T) : Clear (spots sp os ++ qs) T.slots (32 * T.size) := by
  have lock : Part T.lock T.object := .offsets (by decide)
  have counter : Part T.counter T.object := .offsets (by decide)
  have gap : Clear (side T) T.slots (32 * T.size) := by
    simp only [Clear, side, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨(w.layout.slotsObject.symm.mono counter).reads,
      (w.layout.slotsObject.symm.mono lock).reads, w.layout.slotsMarks.symm.reads,
      w.layout.slotsEpochs.symm.reads⟩
  intro x mem
  rcases List.mem_append.mp mem with mem | mem
  · exact (w.own T.slotRange (by simp)).2.2.clear small x mem
  · exact gap x (sub x mem)

/-- The facts survive writes to other ranges. -/
theorem Held.after (h : Held T P sp m) (w : World p frame.zone sp T I cell guard m)
    (keep : Changes (spots sp os ++ qs) m heap) (small : Within frame.zone os)
    (sub : ∀ q ∈ qs, q ∈ side T)
    (one : ∀ r ∈ os, ∀ i : Fin 48, r.2 ≤ (0#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (two : ∀ r ∈ os, ∀ i : Fin 32, r.2 ≤ (136#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (three : ∀ r ∈ os, ∀ i : Fin 32, r.2 ≤ (320#64 + BitVec.ofNat 64 i.val - r.1).toNat) :
    Held T P sp heap := by
  have wide : ∀ q ∈ qs, q ∈ T.moving := fun q mem => side_moving q (sub q mem)
  refine ⟨h.locs.after keep (clearFrame w _ _ wide (by decide) two), fun k lt => ?_,
    h.sound.after w.layout keep (clearSlots w small sub), ?_⟩
  · have clear := clearFrame w 0#64 48 wide (by decide) one
    rw [BitVec.add_zero] at clear
    rw [keep.read (clear.field (8 * k) 8 (by omega))]
    exact h.links k lt
  · rw [keep.argument (len := 32#64) (clearFrame w _ _ wide (by decide) three)]
    exact h.entry

/-- They survive when the current entry goes to a place of the table. -/
theorem Held.put {i : Nat} (h : Held T P sp m) (w : World p frame.zone sp T I cell guard m)
    (keep : Changes (spots sp [low] ++ [(T.slot i, 32)]) m heap) (lt : i < T.size)
    (copied : argument heap (T.slot i) 32#64 = argument m (sp + 320#64) 32#64) :
    Held T P sp heap := by
  have small : Within frame.zone [low] := by decide
  have wide : Changes (spots sp [low] ++ [T.slotRange]) m heap := keep.parts fun x mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨x, List.mem_append_left _ mem, .refl⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨T.slotRange, by simp, CacheTable.slot_part w.layout lt⟩
  have sub : ∀ q ∈ [T.slotRange], q ∈ T.moving := by simp [CacheTable.moving]
  refine ⟨h.locs.after wide (clearFrame w _ _ sub (by decide) (by decide)), fun k few => ?_,
    h.sound.put w.layout keep ((w.own T.slotRange (by simp)).2.2.clear small) lt
      (copied ▸ h.entry), ?_⟩
  · have clear := clearFrame (os := [low]) w 0#64 48 sub (by decide) (by decide)
    rw [BitVec.add_zero] at clear
    rw [wide.read (clear.field (8 * k) 8 (by omega))]
    exact h.links k few
  · rw [wide.argument (len := 32#64) (clearFrame w _ _ sub (by decide) (by decide))]
    exact h.entry

end BtcLean.Impl.ISA.RV64.CacheInsert
