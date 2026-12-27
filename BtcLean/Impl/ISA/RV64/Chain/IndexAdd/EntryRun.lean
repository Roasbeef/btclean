import BtcLean.Impl.ISA.RV64.Chain.HeaderInsert
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Added
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Frame
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Wrote
import BtcLean.Impl.ISA.RV64.Chain.SealedRun
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter

/-!
  # The state of `AddToBlockIndex` after the insertion of the node on RV64

  Checked claims:
  * `EntryRun.clear`: the caller's other memory is apart from the new table.
  * `EntryRun.nodeClear`: the new node behind its link is apart from the links of the table.
  * `EntryRun.kept`, `EntryRun.late`: the caller's other memory and the new entry are in use.
  * `EntryRun.stays`: the table survives a step that changes the stack, the new entry, the
    pointer to the best entry and the set of changed entries.
  * `EntryRun.step`: the state survives a step that changes the stack and the new entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The table holds the new node `z` for the header `x`. The memory was `m` at the start. The
array for `n'` buckets is at `c` and the blocks `gone` were returned. -/
structure EntryRun (p : Permissions) (lib : Library) (H : Heap (Data p)) (M b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (t : Shape) (x : BlockHeader) (cell : Word)
    (r : Nat → Word) (m : Memory) (z c : Word) (n' : Nat) (ks' : List Word)
    (gone : List (Word × Nat)) (d : Nat) (heap : Memory) : Prop where
  /-- The frame. -/
  frame : IndexFrame p lib cell r heap
  /-- Read-only bytes are the same. -/
  same : Frozen p m heap
  /-- The program may use the node. -/
  own : Owned p.readable p.writable 16 (z, 200)
  /-- The node is a block. -/
  live : H.block heap z 200
  /-- The block is new. -/
  fresh : Unused H m (z, 200)
  /-- The nodes. -/
  perm : ks'.Perm (z :: ks)
  /-- The old array was returned, or no block. -/
  old : gone = [] ∨ gone = oldArray (M + 480#64) b n
  /-- The array is the old one or new. -/
  array : c = b ∧ n' = n ∨ Unused H m (c, 8 * n')
  /-- The steps so far. -/
  since : Since H gone (insertParts M b n ks r) d m heap
  /-- The table. From now on the program does not write the block hash of the node. -/
  table : TableAt (p.sealed (nodeSeal z)) H (M + 480#64) c n' ks'
    (Function.update name z x.hash) heap

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell z c : Word}
  {n n' d e : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r : Nat → Word} {m heap fin : Memory}
  {gone S : List (Word × Nat)}

/-- Bytes that do not change can be sealed. -/
theorem frozen_sealed (same : Frozen p m heap) (copy : ∀ s ∈ S, Copy m heap s.1 s.1 s.2) :
    Frozen (p.sealed S) m heap := fun a no => by
  by_cases out : Outside S a
  · exact same a fun yes => no ⟨yes, out⟩
  · obtain ⟨s, mem, hit⟩ : ∃ s ∈ S, Hits s a := by
      by_contra none
      exact out (outside_iff.mpr fun s mem hit => none ⟨s, mem, hit⟩)
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact copy s mem i lt

/-- The caller's other memory is apart from the new table. -/
theorem EntryRun.clear (run : EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone d heap)
    {q : Word × Nat} (own : H.Owned m q.1 q.2)
    (gap : ∀ s ∈ tableParts (M + 480#64) b n ks, Apart q s) :
    ∀ s ∈ tableParts (M + 480#64) c n' ks', Apart q s := by
  intro s mem
  simp only [tableParts, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | ⟨y, mem, rfl⟩
  · exact gap _ (.head _)
  · rcases run.array with ⟨rfl, rfl⟩ | new
    · exact gap _ (.tail _ (.head _))
    · exact (new.apart own).symm
  · rcases List.mem_cons.mp (run.perm.mem_iff.mp mem) with rfl | mem
    · exact (run.fresh.apart own).symm
    · exact gap _ (by simp [tableParts, mem])

/-- The new node behind its link is apart from the links of the table. -/
theorem EntryRun.nodeClear
    (run : EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone d heap) :
    ∀ s ∈ linkParts (M + 480#64) c n' ks', Apart (z + 8#64, 192) s := by
  have mine : z ∈ ks' := run.perm.mem_iff.mpr (.head _)
  have entry : Part (z + 8#64, 192) (z, 200) := by region
  obtain ⟨first, second, rest⟩ := by
    simpa only [tableParts, List.pairwise_cons] using run.table.apart
  intro s mem
  simp only [linkParts, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | ⟨y, mem, rfl⟩
  · exact ((first (z, 200) (by simp [mine])).mono_right entry).symm
  · exact ((second (z, 200) (by simp [mine])).mono_right entry).symm
  · by_cases eq : y = z
    · subst eq
      region
    · have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
      have := rest.forall (a := (z, 200)) (b := (y, 200)) (by simp [mine]) (by simp [mem])
        (by simpa using Ne.symm eq)
      exact (this.mono entry).mono_right (by region)

/-- The links are parts of the table. -/
theorem link_part {h : Word} {s : Word × Nat} (mem : s ∈ linkParts h b n ks) :
    ∃ q ∈ tableParts h b n ks, Part s q := by
  simp only [linkParts, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | ⟨y, mem, rfl⟩
  · exact ⟨_, .head _, .refl⟩
  · exact ⟨_, .tail _ (.head _), .refl⟩
  · exact ⟨(y, 200), by simp [tableParts, mem], by region⟩

/-- The memory that the function changes after the insertion was in use, or belongs to the
new entry. -/
theorem IndexSite.late (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    {q : Word × Nat} (mem : q ∈ lateParts M z t r) : q = (z + 40#64, 152) ∨
      H.Owned m q.1 q.2 ∧ (∀ s ∈ tableParts (M + 480#64) b n ks, Apart q s) ∧
        ∃ s ∈ wroteParts M b n ks t r, Part q s := by
  simp only [lateParts, List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | mem
  · refine .inr ⟨used_part site.stackTaken (by dsimp only; region), ?_, _, .head _, by region⟩
    exact fun s mem => (site.gap s (by simp [indexParts, mem])).mono (by region)
  · exact .inl rfl
  · exact .inr ⟨site.slotTaken, fun s mem => site.slotGap s (by simp [indexParts, mem]),
      _, .tail _ (.head _), .refl⟩
  · exact .inr ⟨site.set.used q mem, fun s inside => site.setGap q mem s (.tail _ inside),
      q, by simp [wroteParts, mem], .refl⟩

/-- The caller's other memory is still in use. -/
theorem EntryRun.kept (run : EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone d heap)
    {q : Word × Nat} (own : H.Owned m q.1 q.2)
    (gap : ∀ s ∈ tableParts (M + 480#64) b n ks, Apart q s) : H.Owned heap q.1 q.2 := fun i lt =>
  run.since.used _ (own i lt) (outside_iff.mpr fun a mem hit => by
    rcases run.old with rfl | rfl
    · exact absurd mem List.not_mem_nil
    · rw [oldArray] at mem
      split at mem
      · exact absurd mem List.not_mem_nil
      · rw [List.mem_singleton.mp mem] at hit
        exact gap (b, 8 * n) (by simp [tableParts]) _ (hits_offset lt) hit)

/-- The late parts are in use. -/
theorem EntryRun.late (run : EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone d heap)
    (site : IndexSite p lib H M b n ks name t key x rest best cell r m) :
    ∀ q ∈ lateParts M z t r, H.Owned heap q.1 q.2 := fun q mem => by
  rcases site.late mem with rfl | ⟨own, gap, _⟩
  · exact used_part (H.inside heap z 200 run.live) (show Part (z + 40#64, 152) (z, 200) by region)
  · exact run.kept own gap

/-- The frame and the table survive a step that changes late parts. -/
theorem EntryRun.stays (run : EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone d heap)
    (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (step : Since H [] S e heap fin) (same : Frozen p heap fin)
    (inside : ∀ s ∈ S, ∃ q ∈ lateParts M z t r, Part s q) :
    IndexFrame p lib cell r fin ∧ H.block fin z 200 ∧ TableAt (p.sealed (nodeSeal z)) H
      (M + 480#64) c n' ks' (Function.update name z x.hash) fin := by
  have entry : Part (z + 40#64, 152) (z, 200) := by region
  have low : Part (r 2 - 104#64, 104) (r 2 - 5088#64, 5088) := by region
  have null := site.host.null
  have mine : z ∈ ks' := run.perm.mem_iff.mpr (.head _)
  have nonzero : z ≠ 0#64 := by
    rintro rfl
    exact null (run.own.read.2 0 (by decide))
  have node := H.inside heap z 200 run.live
  have sealGap (s : Word × Nat) (mem : s ∈ S) (a : Word × Nat) (sealed : a ∈ nodeSeal z) :
      Apart s a := by
    obtain ⟨q, inside, part⟩ := inside s mem
    refine Apart.mono ?_ part
    have small : Part a (z, 200) := by
      simp only [nodeSeal, List.mem_cons, List.not_mem_nil, or_false] at sealed
      rcases sealed with rfl | rfl <;> region
    rcases site.late inside with rfl | ⟨own, _⟩
    · simp only [nodeSeal, List.mem_cons, List.not_mem_nil, or_false] at sealed
      rcases sealed with rfl | rfl <;> region
    · exact ((run.fresh.apart own).mono small).symm
  have links (s : Word × Nat) (mem : s ∈ S) :
      ∀ a ∈ linkParts (M + 480#64) c n' ks', Apart s a := fun a link => by
    obtain ⟨q, inside, part⟩ := inside s mem
    refine Apart.mono ?_ part
    rcases site.late inside with rfl | ⟨own, gap, _⟩
    · exact (run.nodeClear a link).mono (by region)
    · obtain ⟨b, inside, part⟩ := link_part link
      exact (run.clear own gap b inside).mono_right part
  have apart (q : Word × Nat) (mem : q ∈ (r 12, 8) :: indexParts M b n ks t) :
      Apart q (r 2 - 104#64, 104) := ((site.gap q mem).mono low).symm
  have stackTaken : H.Owned m (r 2 - 104#64) 104 := used_part site.stackTaken low
  have stack : H.Owned heap (r 2 - 104#64) 104 :=
    run.kept (q := (r 2 - 104#64, 104)) stackTaken fun s mem =>
      (apart s (by simp [indexParts, mem])).symm
  refine ⟨run.frame.copied same (step.copy stack fun s mem => ?_),
    step.blocks _ _ (by decide) nonzero run.live (by simp),
    run.table.linked step (frozen_sealed same fun s mem => ?_) null fun s mem =>
      .inr (links s mem)⟩
  · obtain ⟨q, inside, part⟩ := inside s mem
    refine Apart.mono ?_ part
    simp only [lateParts, List.mem_cons] at inside
    rcases inside with rfl | rfl | rfl | inside
    · region
    · exact (run.fresh.apart stackTaken).mono entry
    · exact apart _ (.head _)
    · exact apart q (by simp [indexParts, inside])
  · exact step.copy (used_part node (by
      simp only [nodeSeal, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> dsimp only <;> region)) fun a inside => sealGap a inside s mem

/-- The parts of the entry are late parts. -/
theorem entry_late {s : Word × Nat} (inside : ∃ q ∈ entryParts z r, Part s q) :
    ∃ q ∈ lateParts M z t r, Part s q := by
  obtain ⟨q, mem, part⟩ := inside
  refine ⟨q, ?_, part⟩
  simp only [entryParts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .head _
  · exact .tail _ (.head _)

/-- The state survives a step that changes the stack and the entry. -/
theorem EntryRun.step (run : EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone d heap)
    (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (step : Since H [] S e heap fin) (same : Frozen p heap fin)
    (inside : ∀ s ∈ S, ∃ q ∈ entryParts z r, Part s q) :
    EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone (d + e) fin := by
  obtain ⟨frame, live, table⟩ := run.stays site step same fun s mem => entry_late (inside s mem)
  refine { run with
    frame := frame
    same := run.same.trans same
    live := live
    since := run.since.after step fun s mem => ?_
    table := table }
  obtain ⟨q, inside, part⟩ := inside s mem
  simp only [entryParts, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact .inl ⟨_, .head _, part.trans (by region)⟩
  · exact .inr fun a hit => run.fresh a ((show Part (z + 40#64, 152) (z, 200) by region) a
      (part a hit))

/-- Stores to the stack and the entry are such a step. -/
theorem EntryRun.stores (run : EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone d heap)
    (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (changes : Changes S heap fin) (inside : ∀ s ∈ S, ∃ q ∈ entryParts z r, Part s q) :
    Since H [] S 0 heap fin := .changes changes fun s mem => by
  obtain ⟨q, late, part⟩ := entry_late (M := M) (t := t) (inside s mem)
  exact used_part (run.late site q late) part

end BtcLean.Impl.ISA.RV64.Chain
