import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Added

/-!
  # The acceptance of a header in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `add_known`: the function accepts a header that the index already has.
  * `add_new`: the function makes an entry for a new header, and the index stays correct.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log : Word} {y : Word}
  {R : List (Word × Nat)} {rest : Branch} {d cost : Nat} {r w u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop}

/-- The index has the header. The function gives the entry to the caller. -/
theorem add_known (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (place : r 13 ≠ 0#64 → (r 13, 8) ∈ R)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + 24 ≤ cost)
    (more : I.nodes.length + 1 < 2 ^ 22) (known : I.Has x.hash) (enough : d + indexCost I ≤ cost)
    (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 342#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) fun v out =>
        ∃ y ∈ I.nodes, I.name y = x.hash ∧
          Accepted p lib H cell R (d + 24) r (y + 40#64) m v out) := by
  have stack := site.stack
  refine from_there (index_call (rest := []) now site cover gap enough more trivial (by decide)
    (fun new => absurd known new) regs) ?_
  rintro v out ⟨regs, same, ⟨y, mem, named, at_, stores⟩ | ⟨new, _⟩⟩
  · have step : Since H [] [(r 2 - 5632#64, 5088)] 0 heap out := .changes stores (by
      simpa using taken_part (now.texts.step.owned site.stackTaken) (by region))
    have now := now.quiet site all (step.parts (by simpa using by region)) same
    have shown := (site.index.table.nodes y mem).shown
    exact (accept_tail now site cover all place few regs at_ (by region)).mono
      fun s ⟨pc, done⟩ => ⟨pc, y, mem, named, done⟩
  · exact absurd known new

/-- A range apart from the stack and the index is apart from the changes of the call. -/
theorem called_apart {e : Word × Nat}
    (deep : Apart (r 2 - 5632#64, 5088) e) (index : ∀ q ∈ I.parts c, Apart e q) :
    ∀ s ∈ calledParts I c r, Apart s e := by
  have table_at : c + 2048#64 + 480#64 = c + 2528#64 := by rw [BitVec.add_assoc]; rfl
  have set_at : c + 2048#64 + 128#64 = c + 2176#64 := by rw [BitVec.add_assoc]; rfl
  intro s mem
  rw [calledParts, table_at, set_at] at mem
  simp only [linkParts, List.mem_cons, List.mem_append, List.mem_map] at mem
  have table (q : Word × Nat)
      (part : q ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes) : Apart q e :=
    (index q (I.table_part part)).symm
  rcases mem with rfl | rfl | (rfl | rfl | ⟨z, inside, rfl⟩) | mem
  · exact deep
  · exact (index _ (.head _)).symm
  · exact (index (c + 2528#64, 56) (by
      simp [HeaderIndex.parts, I.tables_eq])).symm.mono (.head (by decide))
  · exact table _ (by simp [tableParts])
  · exact (table (z, 200) (by simp [tableParts, inside])).mono (.head (by decide))
  · exact (index s (I.changed_part mem)).symm

/-- The returned array is apart from a range that is apart from the index. -/
theorem gone_apart {gone : List (Word × Nat)} {e : Word × Nat}
    (old : gone = [] ∨ gone = oldArray (c + 2048#64 + 480#64) I.array I.buckets)
    (index : ∀ q ∈ I.parts c, Apart e q) : ∀ s ∈ gone, Apart s e := by
  intro s mem
  rcases old with rfl | rfl
  · exact absurd mem List.not_mem_nil
  · rw [oldArray] at mem
    split at mem
    · exact absurd mem List.not_mem_nil
    · rw [List.mem_singleton.mp mem]
      exact (index _ (I.table_part (by simp [tableParts]))).symm

/-- The places of the result for the caller. -/
abbrev lastParts (r : Nat → Word) : List (Word × Nat) :=
  stackOf r :: if r 13 = 0#64 then [] else [(r 13, 8)]

/-- The index does not have the header. The function makes an entry on top of the entry in the
node `y` and gives it to the caller. -/
theorem add_new (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (place : r 13 ≠ 0#64 → (r 13, 8) ∈ R)
    (fresh : FreshState p H (r 12) heap)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + indexCost I + 24 ≤ cost)
    (more : I.nodes.length + 1 < 2 ^ 22) (new : ¬I.Has x.hash) (mem : y ∈ I.nodes)
    (previous : I.name y = x.prevBlockHash) (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 342#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) fun v out =>
        Leaving cell r v 1#64 ∧ Frame p lib cell r out ∧ ∃ J z gone,
          Added p H c I J x y z gone (R ++ calledParts I c r) (d + indexCost I + 24) r m out) := by
  have stack := site.stack
  have short := site.index.low y mem
  refine from_there (index_call (rest := I.branch y) now site cover gap (by omega) more
    ((site.index.entries y mem).frozen now.same) (by
      rw [HeaderIndex.branch, List.length_cons]
      omega) (fun _ => ⟨y, mem, previous, rfl, List.cons_ne_nil _ _⟩) regs) ?_
  rintro v mid ⟨regs, same, ⟨w, inside, named, _⟩ | ⟨_, z, b, n, ks, gone, at_, entry⟩⟩
  · exact absurd (List.mem_map.mpr ⟨w, inside, named⟩) new
  have index := now.index site gap
  have null := site.host.null
  obtain ⟨t, key, grown, others⟩ := index.grown (q := (r 2 - 5632#64, 5088)) null mem entry rfl
    fun s part => (site.indexGap s part).1.mono (by region)
  have old := entry.old
  -- the ranges of the caller that keep their bytes
  have keep {e : Word × Nat} (own : H.Owned heap e.1 e.2) (deep : Apart (r 2 - 5632#64, 5088) e)
      (off : ∀ q ∈ I.parts c, Apart e q) : Copy heap mid e.1 e.1 e.2 := fun _ lt =>
    entry.since.keeps.byte own (fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (gone_apart old off s mem).reads
      · exact (called_apart deep off s mem).reads) lt
  have still {e : Word × Nat} (own : H.Owned heap e.1 e.2) (off : ∀ q ∈ I.parts c, Apart e q) :
      H.Owned mid e.1 e.2 := fun i lt => entry.since.used _ (own i lt) (outside_iff.mpr
    fun s mem hit => gone_apart old off s mem _ hit (hits_offset lt))
  have first := now.texts.step
  have stackIn : H.Owned heap (stackOf r).1 (stackOf r).2 := first.owned site.stackTaken
  have stateIn : H.Owned heap (r 12) 72 := first.owned site.state.taken
  have offStack : ∀ q ∈ I.parts c, Apart (stackOf r) q := fun q part => (site.indexGap q part).1
  have offState : ∀ q ∈ I.parts c, Apart (r 12, 72) q := fun q part => (site.indexGap q part).2.1
  have whole : Since H gone (R ++ calledParts I c r) (d + indexCost I) m mid :=
    (first.parts fun q mem => ⟨q, List.mem_append_left _ mem, .refl⟩).front entry.since
      fun q mem => .inl ⟨q, List.mem_append_right _ mem, .refl⟩
  -- the state
  have state : FreshState p H (r 12) mid := by
    obtain ⟨object, _, mode, reason, message⟩ := fresh
    have copy : Copy heap mid (r 12) (r 12) 72 :=
      keep (e := (r 12, 72)) stateIn (site.stateGap.mono (by region)) offState
    exact ⟨object, still (e := (r 12, 72)) stateIn offState, by rv_fact, by rv_fact, by rv_fact⟩
  -- the new surroundings
  have outsider : z ∉ I.nodes := fun inside =>
    apart_ne (entry.fresh.apart (index.table.live z inside)) (by decide) (by decide) rfl
  have after := Site.after (d := d + indexCost I) (cost := 24) (site.less few) whole
    (now.same.trans same) (fun s mem => ⟨(gone_apart old offStack s mem).symm,
      (gone_apart old offState s mem).symm, fun some =>
        (gone_apart old (fun q part => (site.indexGap q part).2.2 some) s mem).symm⟩) state grown
    (by
      obtain ⟨w, inside, named⟩ := List.mem_map.mp site.known
      refine List.mem_map.mpr ⟨w, entry.perm.mem_iff.mpr (.tail _ inside), ?_⟩
      have other : w ≠ z := by
        rintro rfl
        exact outsider inside
      rw [HeaderIndex.grown_name, Function.update_of_ne other, named])
    fun s part => ⟨others _ _ stackIn offStack s part, others _ _ stateIn offState s part,
      fun some => others _ _ (first.owned (site.place some).2.1)
        (fun q part => (site.indexGap q part).2.2 some) s part⟩
  have parts : ∀ s ∈ lastParts r, ∃ q ∈ R ++ calledParts I c r, Part s q := by
    intro s mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, List.mem_append_left _ all, .refl⟩
    · split at mem
      · exact absurd mem List.not_mem_nil
      · rename_i some
        rw [List.mem_singleton.mp mem]
        exact ⟨_, List.mem_append_left _ (place some), .refl⟩
  have top : Part (r 2 - 120#64, 120) (stackOf r) := by region
  have digest : Part (r 2 - 216#64, 32) (stackOf r) := by region
  have here : Inside p lib H cell x (lastParts r) 0 [] r mid mid := by
    refine .start (now.frame.copied same (keep (e := (r 2 - 120#64, 120))
      (taken_part stackIn top) (by region) fun q part => (offStack q part).mono top)) .refl
      (Spells.copied now.hash ?_) .refl
    rw [show x.hash.bytes.length = 32 from x.hash.length_val]
    exact keep (e := (r 2 - 216#64, 32)) (taken_part stackIn digest) (by region)
      fun q part => (offStack q part).mono digest
  have own := entry.own
  refine (accept_tail here after cover (.head _) (fun some => by simp [lastParts, some])
    (by omega) regs at_ (by region)).mono ?_
  rintro ⟨_, w, out⟩ ⟨pc, leaving, frame, later, since, given⟩
  dsimp only at pc leaving frame later since given
  -- the last calls keep the new entry
  have away : ∀ s ∈ lastParts r, ∀ q ∈ (I.grown z x (I.branch y) (nextBest heap I.best (z + 40#64)
      (coreChainWork (x :: (I.branch y).headers))) b n ks t key).parts c, Apart s q := by
    intro s mem q part
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (after.indexGap q part).1
    · split at mem
      · exact absurd mem List.not_mem_nil
      · rename_i some
        rw [List.mem_singleton.mp mem]
        exact (after.indexGap q part).2.2 some
  have node : Copy mid out z z 200 := since.copy (H.block_owned entry.live) fun s mem =>
    away s mem (z, 200) (HeaderIndex.table_part (by
      simp [tableParts, HeaderIndex.grown, entry.perm.mem_iff]))
  have status := entry.status
  have best : nextBest heap I.best (z + 40#64) (coreChainWork (x :: (I.branch y).headers)) =
      nextBest m I.best (z + 40#64) (coreChainWork (x :: (I.branch y).headers)) := by
    by_cases none : I.best = 0#64
    · simp [nextBest, none]
    · rw [nextBest, nextBest, (fixed_copy now.same (index.bestWork none).fixed).number]
  refine ⟨pc, leaving, frame, I.grown z x (I.branch y) _ b n ks t key, z, gone,
    now.same.trans (same.trans later),
    whole.after since fun q mem => .inl (parts q mem), given, ?_, entry.fresh.since first,
    entry.perm, rfl, rfl, ⟨rfl, rfl⟩, best, by rv_fact, ?_⟩
  · rwa [BitVec.add_assoc] at old
  · refine grown.since since (frozen_sealed later fun s mem => ?_) null away
    have part : Part s (z, 200) := by
      simp only [entrySeal, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> region
    intro i lt
    obtain ⟨j, small, eq⟩ := (part _ (hits_offset lt)).offset
    exact (congrArg out eq).symm.trans ((node j small).trans (congrArg mid eq))

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
