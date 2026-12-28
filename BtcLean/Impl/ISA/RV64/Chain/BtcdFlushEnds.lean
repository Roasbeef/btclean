import BtcLean.Impl.ISA.RV64.Chain.BtcdFlushState
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse

/-!
  # The ends of btcd's flushToDB

  Checked claims:
  * `leads_flushEmpty`: an empty set stays as it is.
  * `leads_flushNone` and `leads_flushSaved`: the function starts a new set. It
    returns no error.
  * `leads_flushFailed`: the set stays, and the function returns the error of the
    database.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {u r : Nat → Word} {m start : Memory}
  {d : Word} {hs : List (Word × Nat)} {K : Finset Word} {e : Nat}

/-- The result of `flushToDB`. The function returns no error and leaves no new
node, or it returns an error and keeps all of them. An error needs a database that can
fail and a node whose block is stored. -/
def Flushed (G : Program) (V : IndexView) (S : Given) (u : Nat → Word) (start : Memory)
    (hs : List (Word × Nat)) (K : Finset Word) (q : Nat → Word) (heap : Memory) : Prop :=
  LockAt heap (u 10 + 24#64) 0#64 0#64 0#64 ∧ ∃ hs' K',
    V.marks heap (readLE heap (u 10 + 56#64) 8) hs' K' ∧ (∀ s ∈ hs', Fresh G start heap hs s) ∧
      (q 10 = 0#64 ∧ K' = ∅ ∨ q 10 ≠ 0#64 ∧ K' = K ∧ V.fails ∧
        ∃ x ∈ K, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64)

/-- A run of the rest of `flushToDB`. -/
abbrev FlushEnds (G : Program) (V : IndexView) (S : Given) (u : Nat → Word) (start : Memory)
    (hs : List (Word × Nat)) (K : Finset Word) (at_ : Word) (r : Nat → Word) (m : Memory) : Prop :=
  Leads G.p G.lib ⟨at_, r, m⟩ (Returned G ⟨btcdRV64IndexFlushBase, u, start⟩
    ((u 2 + 8#64, 8) :: (u 10 + 24#64, 24) :: (u 10 + 56#64, 8) :: hs) (3 * G.fee)
    (Flushed G V S u start hs K))

set_option maxRecDepth 65536 in
/-- The set is empty. -/
theorem leads_flushEmpty (lib : IndexLibrary G V) (st : FlushState G V S u start hs d ∅ e r m) :
    FlushEnds G V S u start hs ∅ 0x2ddd1a#64 r m := by
  obtain ⟨now, pool, marks, set, taken, back, arg, spot, jumps, locks, code, top, thread, thread',
    link, frame, spill, lock, dirty, away, away'⟩ := st
  unfold FlushEnds
  delta flushRanges at now pool
  go_run
  go_keep pool leads_writeUnlock locks with q heap free
  go_run
  go_return
  replace marks := lib.marks_same marks bytes
  refine ⟨free, hs, ∅, ?_, pool.fresh _, .inl ⟨rfl, rfl⟩⟩
  simp only [readMemory]
  exact marks

set_option maxRecDepth 65536 in
/-- No node of the set has its block data. -/
theorem leads_flushNone (rt : Runtime G) (lib : IndexLibrary G V)
    (st : FlushState G V S u start hs d K e r m) (cheap : G.fee ≤ e) :
    FlushEnds G V S u start hs K 0x2dddde#64 r m := by
  obtain ⟨now, pool, -, set, taken, back, arg, spot, jumps, locks, code, top, thread, thread',
    link, frame, spill, lock, dirty, away, away'⟩ := st
  unfold FlushEnds
  delta flushRanges at now pool
  have barrier := rt.flag
  have still := now.world.still
  clear pool
  go_run
  refine leads_small lib now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_8 =>
    go_next q heap ⟨hs', pool, fresh, marks⟩
    go_run
    go_meet_keep pool 0x2dde06 [10, 5 ↦ u 10] with v heap
    replace marks := lib.marks_same marks bytes
    clear bytes
    go_run
    go_keep pool leads_writeUnlock locks with x heap free
    · exact taken.same (by region)
    go_run
    go_return
    refine ⟨free, hs', ∅, ?_, fun s mem => Fresh.last (.more (fresh s mem)
      (List.nil_subset _)) (pool.held s mem), .inl ⟨rfl, rfl⟩⟩
    simp only [readMemory]
    exact lib.marks_same marks bytes
  all_goals go_side

set_option maxRecDepth 65536 in
/-- The database has all nodes. -/
theorem leads_flushSaved (rt : Runtime G) (lib : IndexLibrary G V)
    (st : FlushState G V S u start hs d K e r m) (cheap : G.fee ≤ e)
    (none : readLE m (u 2 + 18446744073709551496#64) 8 = 0#64) :
    FlushEnds G V S u start hs K 0x2ddd9e#64 r m := by
  obtain ⟨now, pool, -, set, taken, back, arg, spot, jumps, locks, code, top, thread, thread',
    link, frame, spill, lock, dirty, away, away'⟩ := st
  unfold FlushEnds
  delta flushRanges at now pool
  have barrier := rt.flag
  have still := now.world.still
  clear pool
  go_run
  refine leads_small lib now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_8 =>
    go_next q heap ⟨hs', pool, fresh, marks⟩
    go_run
    go_meet_keep pool 0x2dddc6 [10, 5 ↦ u 10] with v heap
    replace marks := lib.marks_same marks bytes
    clear bytes
    go_run
    go_keep pool leads_writeUnlock locks with x heap free
    · exact taken.same (by region)
    go_run
    go_return
    refine ⟨free, hs', ∅, ?_, fun s mem => Fresh.last (.more (fresh s mem)
      (List.nil_subset _)) (pool.held s mem), .inl ⟨?_, rfl⟩⟩
    · simp only [readMemory]
      exact lib.marks_same marks bytes
    · simp only [↓readPut]
  all_goals go_side

set_option maxRecDepth 65536 in
/-- The database has reported an error. -/
theorem leads_flushFailed (lib : IndexLibrary G V)
    (st : FlushState G V S u start hs d K e r m)
    (some : readLE m (u 2 + 18446744073709551496#64) 8 ≠ 0#64) (fails : V.fails)
    (data : ∃ x ∈ K, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64) :
    FlushEnds G V S u start hs K 0x2dddca#64 r m := by
  obtain ⟨now, pool, marks, set, taken, back, arg, spot, jumps, locks, code, top, thread, thread',
    link, frame, spill, lock, dirty, away, away'⟩ := st
  unfold FlushEnds
  delta flushRanges at now pool
  go_run
  go_keep pool leads_writeUnlock locks with q heap free
  go_run
  go_return
  refine ⟨free, hs, K, ?_, pool.fresh _, .inr ⟨?_, rfl, fails, data⟩⟩
  · simp only [readMemory]
    exact lib.marks_same marks bytes
  · simpa only [↓readPut, readMemory] using some

end BtcLean.Impl.ISA.RV64.Chain
