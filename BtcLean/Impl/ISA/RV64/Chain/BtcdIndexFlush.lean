import BtcLean.Impl.ISA.RV64.Chain.BtcdFlushEnds
import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexScan
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxMap
import BtcLean.Impl.ISA.RV64.Chain.Go.Database

/-!
  # Saving btcd's block index

  Checked claims:
  * `leads_indexFlush`: `flushToDB` saves the new nodes. It uses the database only
    if one of them has its block data, so headers alone cannot fail here.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {u r : Nat → Word} {m start : Memory}
  {d f : Word} {hs : List (Word × Nat)} {K : Finset Word} {e : Nat}

set_option maxRecDepth 65536 in
/-- Some node has its block data, so the function opens a transaction. -/
theorem leads_flushUpdate (rt : Runtime G) (lib : IndexLibrary G V) (db : Database G V S (u 10) f)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (st : FlushState G V S u start hs d K e r m) (cheap : 3 * G.fee ≤ e) (nodes : Nodes G S K)
    (data : ∃ x ∈ K, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64) :
    FlushEnds G V S u start hs K 0x2ddd4a#64 r m := by
  obtain ⟨now, pool, marks, set, taken, back, arg, spot, jumps, locks, code, top, thread, thread',
    link, frame, spill, lock, dirty, away, away'⟩ := st
  have ⟨dbShown, dbOwn, tableShown, tableOwn, method, even, _⟩ := db
  have size : readLE S.start 0x506960#64 8 = 16#64 := type.read 0 8 16 (by decide)
  have shape : Within S.I (0x506960#64, 48) := type.own
  unfold FlushEnds
  delta flushRanges at now pool
  have barrier := rt.flag
  have still := now.world.still
  go_run
  have live := pool.live
  go_keep pool rt.newObject _ _ _ 16 8 with q heap ⟨fresh, object, zeros⟩
  replace pool := pool.cons fresh live
  replace marks := lib.marks_same marks bytes
  clear live bytes zeros
  go_run
  go_meet_keep pool 0x2ddd7e [5 ↦ u 10, 10] with v heap
  replace marks := lib.marks_same marks bytes
  clear bytes
  go_run
  rw [Symbolic.even_target _ even]
  refine leads_update db now pool ?_ ?_ ?_ ?_ ?_ nodes ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_5 =>
    simp only [readMemory]
    refine lib.marks_same marks (pool.same (w := [(q 10, 16)]) ?_ ?_) <;> go_side
  case refine_17 =>
    go_next x heap ⟨pool, bytes, works⟩
    replace marks := lib.marks_same marks bytes
    replace taken := taken.same (m' := heap) (by region)
    go_run
    have st : FlushState G V S u start hs d K (e - G.fee - G.fee) x _ :=
      ⟨(now.stores ?_).less ?_ ?_ ?_ le_rfl le_rfl, (pool.less ?_).stores now.able ?_,
        lib.marks_same marks (pool.same (w := [(u 2 + 18446744073709551496#64, 16)]) ?_ ?_), ?_,
        taken.same ?_, ?_, ?_, ?_, jumps, locks, code, ‹_›, ‹_›, thread', link, frame, spill, lock,
        dirty, away, away'⟩
    · refine leads_branch (fun fine => ?_) (fun error => ?_)
      · exact leads_flushSaved rt lib st (by omega) (by simpa only [readMemory] using fine)
      · exact leads_flushFailed lib st (by simpa only [readMemory] using error)
          (works error) data
    all_goals first | region | simp only [readMemory]
  all_goals go_side
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- `flushToDB` saves the new nodes and empties their set. -/
theorem leads_indexFlush (rt : Runtime G) (lib : IndexLibrary G V) (db : Database G V S (r 10) f)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 24#64, 24), (r 10 + 56#64, 8)] hs
      (G.deep + 48 + 152) (3 * G.fee)) (able : ∀ s ∈ hs, Able G S s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (lock : Owned G.p.readable G.p.writable 8 (r 10 + 24#64, 24))
    (dirty : Owned G.p.readable G.p.writable 8 (r 10 + 56#64, 8))
    (free : LockAt m (r 10 + 24#64) 0#64 0#64 0#64) (set : readLE m (r 10 + 56#64) 8 = d)
    (marks : V.marks m d hs K) (nodes : Nodes G S K) :
    Leads G.p G.lib ⟨btcdRV64IndexFlushBase, r, m⟩
      (Returned G ⟨btcdRV64IndexFlushBase, r, m⟩
        ([(r 2 + 8#64, 8), (r 10 + 24#64, 24), (r 10 + 56#64, 8)] ++ hs) (3 * G.fee)
        (Flushed G V S r m hs K)) := by
  have pool := ready.pool (l := []) able (fun _ _ _ mem => (nomatch mem)) (n := 152) (by omega) rfl
  have ready' := ready.known (l := [])
  clear ready able
  have dbShown := db.shown
  obtain ⟨some, count, own, zero⟩ := lib.count marks
  go_start 152
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  go_keep pool leads_writeLock locks with q heap taken
  · exact free.same (by region)
  replace marks := lib.marks_same marks bytes
  have first : readLE heap d 8 = 0#64 ↔ K = ∅ := (lib.count marks).2.2.2
  clear zero bytes
  go_run
  rw [ite_eq_right some]
  go_run
  by_cases empty : K = ∅
  · subst empty
    rw [ite_eq_left (first.mpr rfl)]
    refine leads_flushEmpty lib (e := 3 * G.fee - 0) (d := d) ⟨now, pool, marks, ?_, taken, ?_, ?_,
      ?_, jumps, locks, code, ?_, ?_, thread, link, frame, spill, lock, dirty, away, separate0⟩
    all_goals simp only [↓readPut, readMemory]
  rw [ite_eq_right (first.not.mpr empty)]
  go_run
  refine leads_start lib now pool (hs := hs) (K := K) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    simp only [↓readPut]
    refine lib.marks_same marks (pool.same (w := [(r 2 + 18446744073709551512#64, 96)]) ?_ ?_) <;>
      go_side
  case refine_12 =>
    simp only [↓readPut]
    refine zeros_of_words (n := 12) rfl fun i lt => ?_
    interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, readMemory]
  case refine_14 =>
    clear pool
    go_next x heap ⟨pool, bytes, todo, inside, visits⟩
    replace marks := lib.marks_same marks bytes
    replace taken := taken.same (m' := heap) (by region)
    clear bytes
    go_run 164
    have scan := leads_flushScan (sp := r 2 + 18446744073709551464#64) (a := r 2 + 8#64)
      (b := r 10 + 24#64) (c := r 10 + 56#64) (r := x) lib code now pool frame
      (Nat.le_add_right _ _)
      (by simpa only [BitVec.add_assoc, addLiterals] using visits) (fun y mem => by
        obtain ⟨own, h, l, chain⟩ := nodes y (inside y mem)
        have node := chain.1.shown
        exact ⟨by region, own⟩) ‹_› ‹_›
    simp only [BitVec.add_assoc, addLiterals] at scan
    refine (scan.frozen G.keep).bind ?_
    clear scan
    clear now pool visits
    rintro ⟨at_, y, last⟩ ⟨⟨top, thread', now, spares, pool, bytes, ends⟩, frozen⟩
    dsimp only at top thread' now spares pool bytes ends frozen
    rv_transport frozen
    have st : FlushState G V S r m hs d K (3 * G.fee) y last :=
      ⟨now, pool, lib.marks_same marks bytes, ?_, taken.same ?_, ?_, ?_, ?_, jumps, locks, code,
        top, thread', thread, link, frame, spill, lock, dirty, away, separate0⟩
    · rcases ends with ⟨rfl, z, mem, data⟩ | ⟨rfl, -⟩
      · exact leads_flushUpdate rt lib db type st le_rfl nodes ⟨z, inside z mem, data⟩
      · exact leads_flushNone rt lib st (by omega)
    all_goals first | region | simp only [readMemory]
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
