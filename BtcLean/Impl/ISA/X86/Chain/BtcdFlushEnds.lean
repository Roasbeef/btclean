import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse
import BtcLean.Impl.ISA.X86.Chain.BtcdFlushState
import BtcLean.Impl.ISA.X86.Chain.Go.IndexCall
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls

/-!
  # The ends of btcd's flushToDB on x86-64

  Checked claims:
  * `leads_flushEmpty`: an empty set stays as it is.
  * `leads_flushNone` and `leads_flushSaved`: the function starts a new set. It
    returns no error.
  * `leads_flushFailed`: the set stays, and the function returns the error of the
    database.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (LockAt)
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {u r : Nat → Word} {m start : Memory}
  {g g₀ : Flags} {fs d : Word} {hs : List (Word × Nat)} {K : Finset Word} {e : Nat}

/-- The result of `flushToDB`. The function returns no error and leaves no new
node, or it returns an error and keeps all of them. An error needs a database that can
fail and a node whose block is stored. -/
def Flushed (G : Program) (V : IndexView) (S : Given) (u : Nat → Word) (start : Memory)
    (hs : List (Word × Nat)) (K : Finset Word) (q : Nat → Word) (heap : Memory) : Prop :=
  LockAt heap (u 0 + 24#64) 0#64 0#64 0#64 ∧ ∃ hs' K',
    V.marks heap (readLE heap (u 0 + 56#64) 8) hs' K' ∧
      (∀ s ∈ hs', Fresh G.base start heap hs s) ∧
      (q 0 = 0#64 ∧ K' = ∅ ∨ q 0 ≠ 0#64 ∧ K' = K ∧ V.fails ∧
        ∃ x ∈ K, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64)

/-- A run of the rest of `flushToDB`. -/
abbrev FlushEnds (G : Program) (V : IndexView) (S : Given) (u : Nat → Word) (g₀ : Flags)
    (start : Memory) (fs : Word) (hs : List (Word × Nat)) (K : Finset Word) (at_ : Word)
    (r : Nat → Word) (g : Flags) (m : Memory) : Prop :=
  Leads G.p G.lib ⟨at_, r, g, m, fs⟩ (Returned G ⟨btcdAMD64IndexFlushBase, u, g₀, start, fs⟩
    ((u 4 + 8#64, 8) :: (u 0 + 24#64, 24) :: (u 0 + 56#64, 8) :: hs) (3 * G.fee)
    (Flushed G V S u start hs K))

set_option maxRecDepth 65536 in
/-- The set is empty. -/
theorem leads_flushEmpty (lib : IndexLibrary G V) (st : FlushState G V S u start hs d ∅ e r m) :
    FlushEnds G V S u g₀ start fs hs ∅ 0x7a33e7#64 r g m := by
  obtain ⟨ready, mid, now, pool, marks, set, taken, arg, spot, locks, code, spill, lock,
    dirty⟩ := st
  unfold FlushEnds
  xgo_resume 152
  delta flushRanges flushHeld at now pool
  xgo_run
  xgo_keep pool leads_writeUnlock locks with q heap free
  · exact taken.same (by region)
  xgo_run
  xgo_return
  replace marks := lib.marks_same marks bytes
  refine ⟨free, hs, ∅, ?_, pool.fresh _, .inl ⟨rfl, rfl⟩⟩
  simp only [readMemory]
  exact marks

set_option maxRecDepth 65536 in
/-- No node of the set has its block data. -/
theorem leads_flushNone (rt : Runtime G) (lib : IndexLibrary G V)
    (st : FlushState G V S u start hs d K e r m) (cheap : G.fee ≤ e) :
    FlushEnds G V S u g₀ start fs hs K 0x7a34d9#64 r g m := by
  obtain ⟨ready, mid, now, pool, -, set, taken, arg, spot, locks, code, spill, lock, dirty⟩ := st
  unfold FlushEnds
  xgo_resume 152
  delta flushRanges flushHeld at now pool
  have barrier := rt.flag
  clear pool
  xgo_run
  refine leads_small lib now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?onward
  case onward =>
    xgo_next q heap ⟨hs', pool, fresh, marks⟩
    xgo_run
    xgo_meet_keep pool 0x7a350c [0, 1 ↦ u 0] with v heap
    replace marks := lib.marks_same marks bytes
    clear bytes
    xgo_run
    xgo_keep pool leads_writeUnlock locks with x heap free
    · exact taken.same (by region)
    xgo_run
    xgo_return
    refine ⟨free, hs', ∅, ?_, fun s mem => Fresh.last (.more (fresh s mem)
      (List.nil_subset _)) (pool.held s mem), .inl ⟨rfl, rfl⟩⟩
    simp only [readMemory]
    exact lib.marks_same marks bytes
  all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The database has all nodes. -/
theorem leads_flushSaved (rt : Runtime G) (lib : IndexLibrary G V)
    (st : FlushState G V S u start hs d K e r m) (cheap : G.fee ≤ e)
    (none : readLE m (u 4 + 18446744073709551488#64) 8 = 0#64) :
    FlushEnds G V S u g₀ start fs hs K 0x7a3485#64 r g m := by
  obtain ⟨ready, mid, now, pool, -, set, taken, arg, spot, locks, code, spill, lock, dirty⟩ := st
  unfold FlushEnds
  xgo_resume 152
  delta flushRanges flushHeld at now pool
  have barrier := rt.flag
  clear pool
  xgo_run
  refine leads_small lib now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?onward
  case onward =>
    xgo_next q heap ⟨hs', pool, fresh, marks⟩
    xgo_run
    xgo_meet_keep pool 0x7a34b5 [0, 1 ↦ u 0] with v heap
    replace marks := lib.marks_same marks bytes
    clear bytes
    xgo_run
    xgo_keep pool leads_writeUnlock locks with x heap free
    · exact taken.same (by region)
    xgo_run
    xgo_return
    refine ⟨free, hs', ∅, ?_, fun s mem => Fresh.last (.more (fresh s mem)
      (List.nil_subset _)) (pool.held s mem), .inl ⟨?_, rfl⟩⟩
    · simp only [readMemory]
      exact lib.marks_same marks bytes
    · simp only [↓readPut]
  all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The database has reported an error. -/
theorem leads_flushFailed (lib : IndexLibrary G V)
    (st : FlushState G V S u start hs d K e r m)
    (some : readLE m (u 4 + 18446744073709551488#64) 8 ≠ 0#64) (fails : V.fails)
    (data : ∃ x ∈ K, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64) :
    FlushEnds G V S u g₀ start fs hs K 0x7a34b9#64 r g m := by
  obtain ⟨ready, mid, now, pool, marks, set, taken, arg, spot, locks, code, spill, lock,
    dirty⟩ := st
  unfold FlushEnds
  xgo_resume 152
  delta flushRanges flushHeld at now pool
  xgo_run
  xgo_keep pool leads_writeUnlock locks with q heap free
  · exact taken.same (by region)
  xgo_run
  xgo_return
  refine ⟨free, hs, K, ?_, pool.fresh _, .inr ⟨?_, rfl, fails, data⟩⟩
  · simp only [readMemory]
    exact lib.marks_same marks bytes
  · simpa only [↓readPut, readMemory] using some

end BtcLean.Impl.ISA.X86.Chain
