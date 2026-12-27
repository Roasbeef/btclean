import BtcLean.Impl.ISA.X86.CacheInsertEnter

/-!
  # What the insertion into Core's signature cache keeps on x86-64

  Between two moves the frame has the current entry and its eight places. Every
  entry of the table and the current entry meet the condition of the cache.

  Checked claims:
  * These facts survive writes to other parts of the frame and to the marks,
    the ages, the counter and the lock.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open ShaReply (argument)
open StackBlock (Within spots)

/-- Every entry of the table and the current entry meet the condition. -/
structure Kept (T : CacheTable) (P : List UInt8 → Prop) (sp : Word) (m : Memory) : Prop where
  /-- Every entry of the table meets the condition. -/
  sound : T.Sound P m
  /-- So does the current entry. -/
  entry : P (argument m (sp + 32#64) 32#64)

/-- The ranges of the table without the entries. -/
abbrev side (T : CacheTable) : List (Word × Nat) := [T.counter, T.lock, T.markRange, T.epochRange]

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard : Word}
  {m heap : Memory} {P : List UInt8 → Prop} {os qs : List (Word × Nat)}

/-- The code may change these ranges. -/
theorem side_moving : ∀ x ∈ side T, x ∈ T.moving := by
  simp [side, CacheTable.moving]

/-- A part of the stack block that the changed ranges miss. -/
theorem clearFrame (w : World p frame.zone sp fs T I guard m) (o : Word) (n : Nat)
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
theorem clearSlots (w : World p frame.zone sp fs T I guard m) (small : Within frame.zone os)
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
theorem Kept.after (h : Kept T P sp m) (w : World p frame.zone sp fs T I guard m)
    (keep : Changes (spots sp os ++ qs) m heap) (small : Within frame.zone os)
    (sub : ∀ q ∈ qs, q ∈ side T)
    (one : ∀ r ∈ os, ∀ i : Fin 32, r.2 ≤ (32#64 + BitVec.ofNat 64 i.val - r.1).toNat) :
    Kept T P sp heap := by
  refine ⟨h.sound.after w.layout keep (clearSlots w small sub), ?_⟩
  rw [keep.argument (len := 32#64)
    (clearFrame w _ _ (fun q mem => side_moving q (sub q mem)) (by decide) one)]
  exact h.entry

/-- The entries of the table survive writes to the frame. -/
theorem Kept.swap (h : Kept T P sp m) (w : World p frame.zone sp fs T I guard m)
    (keep : Changes (spots sp os) m heap) (small : Within frame.zone os)
    (fresh : P (argument heap (sp + 32#64) 32#64)) : Kept T P sp heap :=
  ⟨h.sound.after w.layout (rs := spots sp os ++ []) (by simpa using keep)
    (clearSlots w small (by simp)), fresh⟩

/-- They survive when the current entry goes to a place of the table. -/
theorem Kept.put {i : Nat} (h : Kept T P sp m) (w : World p frame.zone sp fs T I guard m)
    (keep : Changes [(T.slot i, 32)] m heap) (lt : i < T.size)
    (copied : P (argument heap (T.slot i) 32#64)) : Kept T P sp heap := by
  have wide : Changes (spots sp [] ++ [T.slotRange]) m heap := keep.parts fun x mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨T.slotRange, by simp, CacheTable.slot_part w.layout lt⟩
  refine ⟨h.sound.put w.layout (rs := []) keep (by simp [Clear]) lt copied, ?_⟩
  rw [wide.argument (len := 32#64)
    (clearFrame w _ _ (by simp [CacheTable.moving]) (by decide) (by simp))]
  exact h.entry

end BtcLean.Impl.ISA.X86.CacheInsert
