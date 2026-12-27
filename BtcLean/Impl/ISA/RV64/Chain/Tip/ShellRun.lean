import BtcLean.Impl.ISA.RV64.Chain.Tip.ChunkRun
import BtcLean.Impl.ISA.RV64.Chain.Tip.NodeListRun

/-!
  # The end of a coin view in Core on RV64

  The program returns the chunks of the memory pool, and then the nodes of the list of chunks.

  Checked claims:
  * `ChunkRun.next`: the state after the return of a chunk.
  * `ChunkRun.link`: the program can go to the next node.
  * `NodeListRun.next`: the state after the return of a node.
  * `ChunkRun.still`, `NodeListRun.still`: the other ranges keep their bytes and blocks.
  * `ViewShell.chunkRun`, `ChunkRun.nodes`: the start of both loops.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H}
  {K : ChainPlace} {cell v a b : Word} {r : Nat → Word} {m mid heap : Memory} {Q : Word × Nat}
  {rs R as bs S : List (Word × Nat)} {i : Stage} {V : ChainView} {n : Nat}
  {c : Word × (Word × Nat)} {cs ds : List (Word × (Word × Nat))}

/-- The program has returned a chunk. -/
theorem ChunkRun.next
    (h : ChunkRun p lib H W K cell r m Q rs i V R as bs n v ds (c :: cs) a b mid)
    (step : H.Release S mid heap c.2.1 c.2.2) (same : Frozen p mid heap)
    (inside : ∀ q ∈ S, Part q Q) :
    ChunkRun p lib H W K cell r m Q rs i V R as bs n v (ds ++ [c]) cs a (readLE mid b 8)
      heap := by
  obtain ⟨run, start, whole, rest, chunks⟩ := h
  obtain ⟨⟨live, pos, nonzero⟩, others⟩ := List.forall_mem_cons.mp chunks
  have since : Since H [c.2] S 0 mid heap := .release step
  have some : ∀ q ∈ [c.2], 0 < q.2 := List.forall_mem_singleton.mpr pos
  have form : as ++ ((v, 456) :: (chunkNodes ds ++ (chunkParts (c :: cs) ++ bs))) =
      (as ++ ((v, 456) :: (chunkNodes ds ++ [(c.1, 24)]))) ++ ([c.2] ++ (chunkParts cs ++ bs)) := by
    simp
  have back : (as ++ ((v, 456) :: (chunkNodes ds ++ [(c.1, 24)]))) ++ (chunkParts cs ++ bs) =
      as ++ ((v, 456) :: (chunkNodes (ds ++ [c]) ++ (chunkParts cs ++ bs))) := by
    simp
  rw [form] at run
  have clear {q : Word × Nat} (mem : q ∈ (as ++ ((v, 456) :: (chunkNodes ds ++ [(c.1, 24)]))) ++
      (chunkParts cs ++ bs)) := run.clear inside mem
  have nodes : ∀ d ∈ ds ++ c :: cs, ∀ q ∈ [c.2] ++ S, Apart q (d.1, 24) := fun d mem => by
    refine clear ?_
    rcases List.mem_append.mp mem with mem | mem
    · have : (d.1, 24) ∈ chunkNodes ds := List.mem_map_of_mem mem
      simp [this]
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp
      · have : (d.1, 24) ∈ chunkParts cs := List.mem_flatMap.mpr ⟨d, mem, .head _⟩
        simp [this]
  have done := run.release since same some fun q mem => .inl (inside q mem)
  have view := clear (q := (v, 456)) (by simp)
  have own : H.Owned mid v 456 := (run.mine (b := (v, 456)) (by simp)).1
  have part : Part (v + 64#64, 8) (v, 456) := by region
  have head : Copy mid heap (v + 64#64) (v + 64#64) 8 := fun j lt =>
    since.keeps.byte (own.field 64 8 (by decide)) (fun q mem =>
      ((view q mem).mono_right part).reads) lt
  rw [back] at done
  refine ⟨done, by rv_fact, ?_, ?_, fun d mem => ?_⟩
  · rw [List.append_assoc]
    exact whole.past since some nodes
  · obtain ⟨eq, _, _, _, _, _, rest⟩ := rest
    rw [eq]
    exact rest.past since some fun d mem => nodes d (List.mem_append_right _ (.tail _ mem))
  · obtain ⟨live', pos', nonzero'⟩ := others d mem
    have mine : d.2 ∈ chunkParts cs := List.mem_flatMap.mpr ⟨d, mem, .tail _ (.head _)⟩
    refine ⟨since.blocks _ _ pos' nonzero' live' (List.forall_mem_singleton.mpr ?_), pos',
      nonzero'⟩
    exact (apart_ne (clear (q := d.2) (by simp [mine]) c.2 (by simp)) pos pos').symm

/-- The return of a chunk does not change the pointer to the next node. -/
theorem ChunkRun.link
    (h : ChunkRun p lib H W K cell r m Q rs i V R as bs n v ds (c :: cs) a b mid)
    (step : H.Release S mid heap c.2.1 c.2.2) (inside : ∀ q ∈ S, Part q Q) :
    readLE heap c.1 8 = readLE mid c.1 8 := by
  have form : as ++ ((v, 456) :: (chunkNodes ds ++ (chunkParts (c :: cs) ++ bs))) =
      (as ++ ((v, 456) :: (chunkNodes ds ++ [(c.1, 24)]))) ++ ([c.2] ++ (chunkParts cs ++ bs)) := by
    simp
  have run := h.run
  rw [form] at run
  have gap := run.clear (b := (c.1, 24)) inside (by simp)
  have own := (run.mine (b := (c.1, 24)) (by simp)).1
  have since : Since H [c.2] S 0 mid heap := .release step
  have copy : Copy mid heap c.1 c.1 24 := fun j lt =>
    since.keeps.byte own (fun q mem => (gap q mem).reads) lt
  rv_fact

/-- The program has returned a node. -/
theorem NodeListRun.next
    (h : NodeListRun p lib H W K cell r m Q rs i V R as bs n v (c :: cs) b mid)
    (step : H.Release S mid heap c.1 24) (same : Frozen p mid heap) (inside : ∀ q ∈ S, Part q Q) :
    NodeListRun p lib H W K cell r m Q rs i V R as bs n v cs (readLE mid b 8) heap := by
  obtain ⟨run, eq, _, _, _, _, _, rest⟩ := h
  have since : Since H [(c.1, 24)] S 0 mid heap := .release step
  have some : ∀ q ∈ [(c.1, 24)], 0 < q.2 := List.forall_mem_singleton.mpr (Nat.succ_pos 23)
  have form : as ++ ((v, 456) :: (chunkNodes (c :: cs) ++ bs)) =
      (as ++ [(v, 456)]) ++ ([(c.1, 24)] ++ (chunkNodes cs ++ bs)) := by simp
  rw [form] at run
  refine ⟨?_, ?_⟩
  · simpa using run.release since same some fun q mem => .inl (inside q mem)
  · rw [eq]
    refine rest.past since some fun d mem => run.clear inside ?_
    have : (d.1, 24) ∈ chunkNodes cs := List.mem_map_of_mem mem
    simp [this]

/-- The return of a chunk keeps the bytes and blocks of the ranges `bs`. -/
theorem ChunkRun.still
    (h : ChunkRun p lib H W K cell r m Q rs i V R as bs n v ds (c :: cs) a b mid)
    (step : H.Release S mid heap c.2.1 c.2.2) (inside : ∀ q ∈ S, Part q Q) :
    RangesKept H bs mid heap := by
  have form : as ++ ((v, 456) :: (chunkNodes ds ++ (chunkParts (c :: cs) ++ bs))) =
      (as ++ ((v, 456) :: (chunkNodes ds ++ [(c.1, 24)]))) ++ ([c.2] ++ (chunkParts cs ++ bs)) := by
    simp
  have run := h.run
  rw [form] at run
  have pos := (h.chunks c (.head _)).2.1
  exact (run.still (.release step) (List.forall_mem_singleton.mpr pos)
    fun q mem => .inl (inside q mem)).mono fun q mem => List.mem_append_right _ mem

/-- So does the return of a node. -/
theorem NodeListRun.still
    (h : NodeListRun p lib H W K cell r m Q rs i V R as bs n v (c :: cs) b mid)
    (step : H.Release S mid heap c.1 24) (inside : ∀ q ∈ S, Part q Q) :
    RangesKept H bs mid heap := by
  have form : as ++ ((v, 456) :: (chunkNodes (c :: cs) ++ bs)) =
      (as ++ [(v, 456)]) ++ ([(c.1, 24)] ++ (chunkNodes cs ++ bs)) := by simp
  have run := h.run
  rw [form] at run
  exact (run.still (.release step) (List.forall_mem_singleton.mpr (Nat.succ_pos 23))
    fun q mem => .inl (inside q mem)).mono fun q mem => List.mem_append_right _ mem

/-- After the return of all chunks the program starts with the nodes. -/
theorem ChunkRun.nodes (h : ChunkRun p lib H W K cell r m Q rs i V R as bs n v ds [] a b heap) :
    NodeListRun p lib H W K cell r m Q rs i V R as bs n v ds a heap :=
  ⟨by simpa using h.run, by simpa using h.whole⟩

/-- The start of the loop. -/
theorem ViewShell.chunkRun (h : ViewShell p H v cs heap)
    (run : TipRun p lib H W K cell r m Q rs i V R (as ++ (((v, 456) :: chunkParts cs) ++ bs)) n
      heap) : ChunkRun p lib H W K cell r m Q rs i V R as bs n v [] cs (readLE heap (v + 64#64) 8)
        (readLE heap (v + 64#64) 8) heap :=
  ⟨by simpa using run, rfl, h.walk, h.walk, h.chunks⟩

end BtcLean.Impl.ISA.RV64.Chain
